// The tasks of a built program that run at once (lib/tasks.wax), included by program.c: a thread for each processor,
// each with an instance of the program and a heap of its own. lib/tasks.wax asks by WASI's sched_yield, which any
// other host answers with nothing: a job not begun yet is begun, one begun is awaited. A job works on a thread's copies of
// the values as they are at its `go`; its error is part of its answer. A job left without an answer runs in its turn, as
// in a plain run: one no thread has taken yet and one that trapped. Once its values have changed it cannot: one not
// taken is waited for, one that trapped is lost, and says so.
// The heaps of all threads share the program's limit: once one of them is full, the threads end, their heaps are freed
// and the remaining jobs run in their turn, on the values as they are then, which is said.
// The values a job reaches are packed once for all threads (wasm-rt-gc-copy.h) and kept while they are unchanged.
#include <pthread.h>
#include <stdatomic.h>
#include "wasm-rt-gc-copy.h"

// wax's calls for it (lib/tasks.wax)
#define TASK(name) w2c_program_task_##name
enum { NOT_BEGUN = 0 };
// what wax writes between a global's name and its type
#define TYPE_MARK ": "
#define HEAP_FULL_SAID "warning: memory is full: the tasks not finished yet run one after the other, on the values as they are then\n"
// what the threads' copies of a job's values may take together: fewer threads take a job whose values are large
#define COPIES_BYTES ((size_t)256 << 20)

typedef struct { uint8_t* begin; size_t size, room; } bytes_held;
static uint8_t* bytes_added(bytes_held* held, const void* bytes, size_t size) {
	if (held->room - held->size < size) {
		held->room = (held->size + size) * 2;
		held->begin = realloc(held->begin, held->room);
		if (!held->begin) { perror("tasks"); exit(1); }
	}
	if (bytes) memcpy(held->begin + held->size, bytes, size);
	held->size += size;
	return held->begin + held->size - size;
}

// The program's values as they are when jobs begin: those the jobs reach, which must stay as they are, and the
// library's own, its caches among them, which may change
typedef struct {
	bytes_held names;    // of the values reached, each ended by 0
	bool whole;          // every value is taken, reached or not
	wasm_rt_gc_parcel_t *reached, *library;
	bytes_held seen;     // the values reached themselves
	bytes_held memory;
	int program_users;   // the program's own hold and its jobs not awaited yet, whose objects stay alive in its heap
	atomic_int users;    // those as one, and the threads that hold a copy
} values_taken;
typedef struct job {
	struct job* next;
	values_taken* values;
	wasm_rt_gc_parcel_t *given, *answer;
	int threads_most; // it is for the first so many threads
	enum { WAITING, RUNNING, ANSWERED, FAILED } state;
} job;

static pthread_mutex_t jobs_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t job_added = PTHREAD_COND_INITIALIZER, job_ended = PTHREAD_COND_INITIALIZER;
static job *first_waiting, **last_waiting = &first_waiting;
static int threads_started, threads_idle;
static struct w2c_wasi__snapshot__preview1* program_wasi;
static _Thread_local bool in_job;
// the program's thread only
static values_taken* values_now;
static job** jobs;
static size_t jobs_begun;
static _Atomic bool take_whole;
static _Atomic bool threads_end; // a heap was full

static bool is_named(const bytes_held* names, const char* name, size_t length) {
	for (const char* at = (const char*)names->begin; at < (const char*)names->begin + names->size; at += strlen(at) + 1)
		if (strlen(at) == length && !memcmp(at, name, length)) return true;
	return false;
}
// A reference no job reaches stays away, unless it may be ø, where its absence would be a value
typedef enum { REACHED, LIBRARY, AWAY } place_of_value;
static place_of_value value_place(const values_taken* values, const char* name, bool is_reference) {
	const char* type = strstr(name, TYPE_MARK);
	if (!type) return LIBRARY;
	if (is_named(&values->names, name, (size_t)(type - name))) return REACHED;
	return !is_reference || values->whole || strchr(type, '?') || strstr(type, "any") ? LIBRARY : AWAY;
}

typedef struct { values_taken* values; wasm_rt_gc_copy_t *reached, *library; size_t compared; bool unchanged; } visit_state;
static void value_taken(void* state, const char* name, void* value, size_t size, bool is_reference) {
	values_taken* values = ((visit_state*)state)->values;
	place_of_value place = value_place(values, name, is_reference);
	if (place == AWAY) return;
	if (place == REACHED) bytes_added(&values->seen, value, size);
	wasm_rt_gc_pack(place == REACHED ? values->reached : values->library, value, size, is_reference);
}
static void value_compared(void* given, const char* name, void* value, size_t size, bool is_reference) {
	visit_state* state = given;
	if (!state->unchanged || value_place(state->values, name, is_reference) != REACHED) return;
	state->unchanged = !memcmp(state->values->seen.begin + state->compared, value, size);
	state->compared += size;
}
static void value_placed(void* given, const char* name, void* value, size_t size, bool is_reference) {
	visit_state* state = given;
	place_of_value place = value_place(state->values, name, is_reference);
	if (place != AWAY) wasm_rt_gc_unpack(place == REACHED ? state->reached : state->library, value, size, is_reference);
}
static bool values_unchanged(w2c_program* program, values_taken* values) {
	visit_state state = {.values = values, .unchanged = true};
	wasm2c_program_visit_globals(program, value_compared, &state);
	return state.unchanged && wasm_rt_gc_is_unchanged(values->reached);
}
static void values_left(values_taken* values) {
	if (atomic_fetch_sub(&values->users, 1) > 1) return;
	wasm_rt_gc_parcel_free(values->reached);
	wasm_rt_gc_parcel_free(values->library);
	free(values->names.begin), free(values->seen.begin), free(values->memory.begin), free(values);
}
static void values_left_by_program(w2c_program* program, values_taken* values) {
	if (--values->program_users) return;
	wasm_rt_gc_parcel_leave(values->library, program->gc_heap);
	wasm_rt_gc_parcel_leave(values->reached, program->gc_heap);
	values_left(values);
}
// the program's values for a job that reaches these names more
static values_taken* values_for(w2c_program* program, const bytes_held* names) {
	bool named = values_now && (values_now->whole || !take_whole);
	for (const char* at = (const char*)names->begin; named && at < (const char*)names->begin + names->size; at += strlen(at) + 1)
		named = is_named(&values_now->names, at, strlen(at));
	if (named && values_unchanged(program, values_now)) return values_now;
	values_taken* values = calloc(1, sizeof *values);
	values->users = values->program_users = 1;
	values->whole = take_whole;
	if (values_now) bytes_added(&values->names, values_now->names.begin, values_now->names.size);
	bytes_added(&values->names, names->begin, names->size);
	values->reached = wasm_rt_gc_parcel_new(program->gc_heap);
	values->library = wasm_rt_gc_parcel_new(program->gc_heap);
	wasm_rt_gc_parcel_follow(values->library, values->reached);
	visit_state state = {.values = values};
	wasm2c_program_visit_globals(program, value_taken, &state);
	wasm_rt_gc_pack_objects(values->reached);
	wasm_rt_gc_pack_objects(values->library);
	bytes_added(&values->memory, w2c_program_memory(program)->data, w2c_program_memory(program)->size);
	if (values_now) values_left_by_program(program, values_now);
	return values_now = values;
}

static values_taken* values_held(values_taken* values) { atomic_fetch_add(&values->users, 1); return values; }

// A thread's instance of the program, and its copy of the values
typedef struct {
	w2c_program program;
	struct w2c_wasi__snapshot__preview1 wasi;
	values_taken* values;
	wasm_rt_gc_copy_t *reached, *library, *given;
} worker;
static void copy_left(wasm_rt_gc_copy_t** copy) {
	if (*copy) wasm_rt_gc_copy_free(*copy);
	*copy = NULL;
}
static void worker_values_left(worker* worker) {
	copy_left(&worker->given), copy_left(&worker->library), copy_left(&worker->reached);
	if (worker->values) values_left(worker->values);
	worker->values = NULL;
}
static void worker_values_placed(worker* worker, values_taken* values) {
	if (worker->values == values) return;
	worker_values_left(worker);
	wasm_rt_gc_heap_t* heap = worker->program.gc_heap;
	worker->values = values_held(values);
	worker->reached = wasm_rt_gc_copy_new(values->reached, heap, NULL);
	worker->library = wasm_rt_gc_copy_new(values->library, heap, worker->reached);
	visit_state state = {.values = values, .reached = worker->reached, .library = worker->library};
	wasm2c_program_visit_globals(&worker->program, value_placed, &state);
	wasm_rt_memory_t* memory = worker->wasi.memory;
	if (memory->size < values->memory.size) wasm_rt_grow_memory(memory, (values->memory.size - memory->size) / memory->page_size);
	memcpy(memory->data, values->memory.begin, values->memory.size);
}
static wasm_rt_gc_parcel_t* job_answer(worker* worker, job* job) {
	w2c_program* program = &worker->program;
	worker_values_placed(worker, job->values);
	worker->given = wasm_rt_gc_copy_new(job->given, program->gc_heap, worker->library);
	wasm_rt_anyref_t asked;
	wasm_rt_gc_unpack(worker->given, &asked, sizeof asked, true);
	TASK(job_run)(program, asked);
	wasm_rt_anyref_t value = TASK(value)(program, asked);
	wasm_rt_gc_parcel_t* answer = wasm_rt_gc_parcel_new(program->gc_heap);
	wasm_rt_gc_pack(answer, &value, sizeof value, true);
	wasm_rt_gc_pack_objects(answer);
	wasm_rt_gc_parcel_leave(answer, program->gc_heap);
	copy_left(&worker->given);
	if (TASK(changes)(program, asked)) worker_values_left(worker); // the next job takes fresh copies
	return answer;
}
static job* taken_from_waiting(job** at) {
	job* taken = *at;
	if (!(*at = taken->next)) last_waiting = at;
	return taken;
}
static job** waiting_for(int thread) {
	job** at = &first_waiting;
	while (*at && (*at)->threads_most <= thread) at = &(*at)->next;
	return at;
}
// none once the threads end
static job* next_job(int thread) {
	pthread_mutex_lock(&jobs_lock);
	threads_idle++;
	while (!threads_end && !*waiting_for(thread)) pthread_cond_wait(&job_added, &jobs_lock);
	threads_idle--;
	job* next = threads_end ? NULL : taken_from_waiting(waiting_for(thread));
	if (next) next->state = RUNNING;
	pthread_mutex_unlock(&jobs_lock);
	return next;
}
static void job_over(job* job, wasm_rt_gc_parcel_t* answer) {
	pthread_mutex_lock(&jobs_lock);
	job->answer = answer;
	job->state = answer ? ANSWERED : FAILED;
	pthread_cond_broadcast(&job_ended);
	pthread_mutex_unlock(&jobs_lock);
}
static void threads_told_to_end(void) {
	pthread_mutex_lock(&jobs_lock);
	threads_end = true;
	pthread_cond_broadcast(&job_added);
	pthread_mutex_unlock(&jobs_lock);
}
static void thread_over(void) {
	pthread_mutex_lock(&jobs_lock);
	threads_started--;
	pthread_cond_broadcast(&job_ended);
	pthread_mutex_unlock(&jobs_lock);
}
static worker* worker_new(void) {
	worker* new = calloc(1, sizeof *new);
	new->wasi = *program_wasi;
	new->wasi.program = &new->program;
	running_wasi = &new->wasi;
	return new;
}
static void worker_free(worker* worker) {
	worker_values_left(worker);
	if (worker->program.gc_heap) wasm2c_program_free(&worker->program);
	wasm_rt_gc_free_thread_heap();
	free(worker);
}
static void* jobs_run(void* thread) {
	wasm_rt_init_thread();
	in_job = true;
	static _Thread_local worker* volatile here;
	static _Thread_local job* volatile current;
	while ((current = next_job((int)(intptr_t)thread))) {
		wasm_rt_trap_t trapped = (wasm_rt_trap_t)wasm_rt_impl_try();
		if (trapped == WASM_RT_TRAP_NONE) {
			if (!here) {
				here = worker_new();
				instantiate(&here->program, &here->wasi);
				here->wasi.memory = w2c_program_memory(&here->program);
			}
			job_over(current, job_answer(here, current));
			continue;
		}
		if (trapped == WASM_RT_TRAP_GC_HEAP) threads_told_to_end();
		// an error raised is the job's own; anything else may be a value that stayed away
		else if (trapped != WASM_RT_TRAP_UNCAUGHT_EXCEPTION) take_whole = true;
		job_over(current, NULL);
		worker_free(here);
		here = NULL;
	}
	if (here) worker_free(here);
	wasm_rt_free_thread();
	thread_over();
	return NULL;
}

static int threads_most(void) { return (int)sysconf(_SC_NPROCESSORS_ONLN); }
static int threads_most_for(const job* job) {
	const values_taken* values = job->values;
	size_t copy = wasm_rt_gc_parcel_size(values->reached) + wasm_rt_gc_parcel_size(values->library) +
		wasm_rt_gc_parcel_size(job->given) + values->memory.size;
	size_t most = COPIES_BYTES / (copy + 1);
	return most < 1 ? 1 : most < (size_t)threads_most() ? (int)most : threads_most();
}
static void thread_added(void) {
	pthread_attr_t attributes;
	pthread_t thread;
	pthread_attr_init(&attributes);
	pthread_attr_setstacksize(&attributes, PROGRAM_STACK_BYTES);
	pthread_attr_setdetachstate(&attributes, PTHREAD_CREATE_DETACHED);
	if (!pthread_create(&thread, &attributes, jobs_run, (void*)(intptr_t)threads_started)) threads_started++;
	pthread_attr_destroy(&attributes);
}
static void job_left(w2c_program* program, job* left) {
	if (left->answer) wasm_rt_gc_parcel_free(left->answer);
	wasm_rt_gc_parcel_leave(left->given, program->gc_heap);
	wasm_rt_gc_parcel_free(left->given);
	values_left_by_program(program, left->values);
	free(left);
}
// The program's heap is full: it gets what the threads hold, and no longer keeps what the jobs were given
static void room_made(void) {
	threads_told_to_end();
	pthread_mutex_lock(&jobs_lock);
	while (threads_started) pthread_cond_wait(&job_ended, &jobs_lock);
	pthread_mutex_unlock(&jobs_lock);
	w2c_program* program = program_wasi->program;
	for (size_t i = 0; i < jobs_begun; i++) {
		if (jobs[i]) job_left(program, jobs[i]);
		jobs[i] = NULL;
	}
	first_waiting = NULL, last_waiting = &first_waiting;
	if (values_now) values_left_by_program(program, values_now);
	values_now = NULL;
	fputs(HEAP_FULL_SAID, stderr);
}
static void job_begun(w2c_program* program, wasm_rt_anyref_t asked) {
	if (!program_wasi) { // the threads read it
		program_wasi = running_wasi;
		wasm_rt_gc_set_on_full(program->gc_heap, room_made);
	}
	bytes_held names = {0};
	for (uint64_t at = 0;; at++) {
		char letter = (char)TASK(reaching)(program, asked, at);
		bytes_added(&names, &(char){letter == '\n' ? 0 : letter}, 1);
		if (!letter) break;
	}
	if (threads_end) { free(names.begin); return; }
	TASK(numbered)(program, asked, jobs_begun + 1);
	job* begun = calloc(1, sizeof *begun);
	begun->values = values_for(program, &names);
	begun->values->program_users++;
	free(names.begin);
	begun->given = wasm_rt_gc_parcel_new(program->gc_heap);
	wasm_rt_gc_parcel_follow(begun->given, begun->values->reached);
	wasm_rt_gc_parcel_follow(begun->given, begun->values->library);
	wasm_rt_gc_pack(begun->given, &asked, sizeof asked, true);
	wasm_rt_gc_pack_objects(begun->given);
	begun->threads_most = threads_most_for(begun);
	if (!(jobs_begun & (jobs_begun + 1))) jobs = realloc(jobs, 2 * (jobs_begun + 1) * sizeof *jobs);
	jobs[jobs_begun++] = begun;
	pthread_mutex_lock(&jobs_lock);
	*last_waiting = begun;
	last_waiting = &begun->next;
	if (!threads_idle && threads_started < begun->threads_most) thread_added();
	pthread_cond_broadcast(&job_added);
	pthread_mutex_unlock(&jobs_lock);
}
// whether a thread answered the job, which is then over; one none took is taken back where the program may run it itself
static bool job_awaited(job* awaited, bool may_run_here) {
	pthread_mutex_lock(&jobs_lock);
	bool begun = awaited->state != WAITING || !may_run_here;
	if (begun) while (awaited->state < ANSWERED) pthread_cond_wait(&job_ended, &jobs_lock);
	else {
		job** at = &first_waiting;
		while (*at != awaited) at = &(*at)->next;
		taken_from_waiting(at);
	}
	pthread_mutex_unlock(&jobs_lock);
	return begun && awaited->state == ANSWERED;
}
static void job_answered(w2c_program* program, wasm_rt_anyref_t asked, uint64_t number) {
	job* awaited = jobs[number - 1];
	if (!awaited) return;
	jobs[number - 1] = NULL;
	bool unchanged = values_unchanged(program, awaited->values) && wasm_rt_gc_is_unchanged(awaited->given);
	if (job_awaited(awaited, unchanged)) {
		wasm_rt_gc_copy_t* copy = wasm_rt_gc_copy_new(awaited->answer, program->gc_heap, NULL);
		wasm_rt_anyref_t value;
		wasm_rt_gc_unpack(copy, &value, sizeof value, true);
		wasm_rt_gc_copy_free(copy);
		TASK(answered)(program, asked, value);
	} else if (!unchanged) TASK(lost)(program, asked);
	job_left(program, awaited);
}
static void task_asked(w2c_program* program) {
	if (in_job || threads_most() < 2) return;
	wasm_rt_anyref_t asked = TASK(asked)(program);
	uint64_t number = TASK(number)(program, asked);
	if (number == NOT_BEGUN) job_begun(program, asked);
	else job_answered(program, asked, number);
}
