// The C entry of a native wax program (wax/extensions/native/build.sh): wasm2c's module of the program, named program,
// run by lib/native/wasi.c, which answers its WASI calls over libc and holds main(); the glue build.sh writes with
// glue.awk calls the C functions the program imports. wasm2c takes no GC type, so the program keeps its texts, lists,
// enums and class instances in the memory (wax/extensions/native/memory.wax); maps, `any`, enums whose cases have
// fields and try/catch stay GC values a native program cannot use
#include <dirent.h>
#include <fcntl.h>
#include <limits.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#ifndef _WIN32
#include <spawn.h>
#include <sys/file.h>
#include <sys/wait.h>
extern char** environ;
#endif
#include "program.h"
#include "native/wasi.c"

// the module's memory, where an address the program gives C points
#define wasi_memory(library) (((struct w2c_wasi__snapshot__preview1*)(library))->memory->data)
#include "native/libraries.h"
// the C function of that name in the process (libc, the executable's, a library it links); a missing one stops here
static void* c_function(const char* name) { return native_function("c", name); }
#include "glue.c"
#include "native/native_call.h"
#include "native/callbacks.h"
#include "native/fields.h"

// the host words of a module the program runs through wasmtime (the native wax's host_words.wax): wasmtime calls this
// with an import's record, and the program's exported host_word answers it (glue.awk defines PROGRAM_HOST_WORD for a program exporting one)
#ifdef PROGRAM_HOST_WORD
// the caller of the host word in progress, whose store the words about a program's own run answer (lib/collector.wax)
static void* calling = NULL;
// the trap that ends the call in progress, of a function the sandbox does not grant; NULL where it is granted
static void* refusal = NULL;
void wax_call_refused(const char* why) { refusal = ((void* (*)(const char*, size_t))c_function("wasmtime_trap_new"))(why, strlen(why)); }
void* wax_host_callback(void* word, void* caller, const void* given, size_t count, void* results, size_t results_count) {
	void* outer = calling;
	calling = caller;
	w2c_program_host_word(running_wasi->program, (u64)word, (u64)caller, (u64)given, count, (u64)results, results_count);
	calling = outer;
	void* ending = refusal;
	refusal = NULL;
	return ending;
}
static void* calling_store(void) { return ((void* (*)(void*))c_function("wasmtime_caller_context"))(calling); }
// a collection of the calling program's heap now, and whether a full heap collects or stops its run
// (warp_context_collecting_set); wasmtime collects only out of a full heap, so a run of paused collecting stops there
void wax_collect(void) {
	if (((void* (*)(void*))c_function("wasmtime_context_gc"))(calling_store())) { fprintf(stderr, "wax: the heap could not be collected\n"); exit(1); }
}
void wax_collecting(int64_t collecting) { ((void (*)(void*, bool))c_function("warp_context_collecting_set"))(calling_store(), collecting); }
#endif

// WASI's path_readlink for a module the native wax runs (run.wax imports_linked), as POSIX's: wasmtime's refuses a link
// to an absolute path, which a path through a linked folder needs (types/host.wax real_path). The path is the root
// folder's from "/", or the current folder's, the process's own; every place it is given must lie in the module's
// memory. A wasmtime value's number is past its kind
enum { CURRENT_FOLDER = 3, ROOT_FOLDER = 4, READLINK_VALUES = 6, WASMTIME_VALUE_BYTES = 32, WASMTIME_NUMBER_AT = 8, WASMTIME_EXTERN_BYTES = 32 };
enum { CLOCK_TIME_AT = 2 };
enum { WASI_BAD_FOLDER = 8, WASI_FAULT = 21, WASI_NAME_TOO_LONG = 37 };
static bool within(uint64_t at, uint64_t length, uint64_t size) { return at + length <= size; }
// the error of the call of these values on a memory of this size, 0 when the link's target and length are written
static uint32_t readlink_answered(uint8_t* memory, size_t size, const uint32_t* value) {
	uint32_t folder = value[0], path_at = value[1], length = value[2], target_at = value[3], room = value[4], used_at = value[5];
	if (folder != CURRENT_FOLDER && folder != ROOT_FOLDER) return WASI_BAD_FOLDER;
	if (!within(path_at, length, size) || !within(target_at, room, size) || !within(used_at, 4, size)) return WASI_FAULT;
	if (length > PATH_MAX) return WASI_NAME_TOO_LONG;
	char path[PATH_MAX + 2] = "/";
	memcpy(path + 1, memory + path_at, length);
	path[length + 1] = 0;
	ssize_t used = readlink(folder == ROOT_FOLDER ? path : path + 1, (char*)memory + target_at, room);
	if (used < 0) return WASI_INVALID;
	memcpy(memory + used_at, &(uint32_t){(uint32_t)used}, 4);
	return 0;
}
// a wasmtime value's 32-bit number, the i-th of those given
static uint32_t given_number(const uint8_t* given, int i) {
	uint32_t number;
	memcpy(&number, given + i * WASMTIME_VALUE_BYTES + WASMTIME_NUMBER_AT, 4);
	return number;
}
// the caller's memory, its size set
static uint8_t* caller_memory(void* caller, size_t* size) {
	uint8_t memory_extern[WASMTIME_EXTERN_BYTES];
	((bool (*)(void*, const char*, size_t, void*))c_function("wasmtime_caller_export_get"))(caller, "memory", strlen("memory"), memory_extern);
	void* context = ((void* (*)(void*))c_function("wasmtime_caller_context"))(caller);
	void* memory = memory_extern + WASMTIME_NUMBER_AT;
	*size = ((size_t (*)(void*, void*))c_function("wasmtime_memory_data_size"))(context, memory);
	return ((uint8_t* (*)(void*, void*))c_function("wasmtime_memory_data"))(context, memory);
}
// a WASI call's error, 0 for none, as its one result
static void* answered(uint8_t* results, uint32_t answer) {
	memset(results, 0, WASMTIME_VALUE_BYTES);
	memcpy(results + WASMTIME_NUMBER_AT, &answer, 4);
	return NULL;
}
void* wax_path_readlink(void* data, void* caller, const uint8_t* given, size_t count, uint8_t* results, size_t results_count) {
	(void)data, (void)count, (void)results_count;
	uint32_t value[READLINK_VALUES];
	for (int i = 0; i < READLINK_VALUES; i++) value[i] = given_number(given, i);
	size_t size;
	uint8_t* bytes = caller_memory(caller, &size);
	return answered(results, readlink_answered(bytes, size, value));
}

// WASI's clock_time_get for a module the native wax runs (run.wax imports_linked), as a native program's (wasi.c
// clock_answered): wasmtime's refuses the CPU clocks and has no instructions clock
void* wax_clock_time_get(void* data, void* caller, const uint8_t* given, size_t count, uint8_t* results, size_t results_count) {
	(void)data, (void)count, (void)results_count;
	size_t size;
	uint8_t* bytes = caller_memory(caller, &size);
	uint32_t time_at = given_number(given, CLOCK_TIME_AT);
	uint64_t time = 0;
	uint32_t answer = within(time_at, sizeof time, size) ? clock_answered(given_number(given, 0), &time) : WASI_FAULT;
	if (!answer) memcpy(bytes + time_at, &time, sizeof time);
	return answered(results, answer);
}

// the native wax's clocks, threads wax cannot start, as the program's code runs on one only. The first (run.wax
// engine_started) ticks an engine's epoch once a second, so a store's epoch deadline counts seconds. wasmtime is found by
// name, so a program that links no wasmtime builds as before
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
static void thread_started(void* (*body)(void*), void* given) {
	pthread_t thread;
	pthread_create(&thread, NULL, body, given);
	pthread_detach(thread);
}
static void* epoch_ticking(void* engine) {
	void (*epoch_incremented)(void*) = (void (*)(void*))native_function("c", "wasmtime_engine_increment_epoch");
	for (;;) { sleep(1); epoch_incremented(engine); }
	return NULL;
}
// the library folder the native wax found beside its compiler (linking.wax), which the programs it runs read
// (lib/host/native/platform.wax library_folder); NULL till it is told
static const char* library_folder = NULL;
void wax_library_folder_set(const char* folder) { library_folder = strdup(folder); }
const char* wax_library_folder(void) { return library_folder; }
// the options of the run the native wax tells the programs it runs, a `name=value` line each (driver.wax options_taken),
// which they read (lib/os.wax run_option); empty till it is told
static const char* run_options = "";
void wax_run_options_set(const char* options) { run_options = strdup(options); }
const char* wax_run_options(void) { return run_options; }
// this system by wasmtime's name for it, whose machine code for a named system uses only what each of its processors has
const char* wax_system_target(void) {
#if defined(__aarch64__)
#define PROCESSOR "aarch64"
#else
#define PROCESSOR "x86_64"
#endif
#if defined(__APPLE__)
	return PROCESSOR "-apple-darwin";
#elif defined(_WIN32)
	return PROCESSOR "-pc-windows-gnu";
#else
	return PROCESSOR "-unknown-linux-gnu";
#endif
}
// an address of the program's memory as a host pointer: the glue hands an address argument over translated (glue.awk
// c_value), so the translated address is the answer (c.wax host_of)
void* wax_host_pointer(void* translated) { return translated; }
// wax's folder in the user's cache folder, where each system has it: macOS's Library/Caches, else XDG_CACHE_HOME, by
// its convention .cache where unset (wabt.sh KEPT_FOLDER is the same one)
const char* wax_cache_folder(void) {
	static char folder[PATH_MAX];
	const char* home = getenv("HOME");
#ifdef __APPLE__
	snprintf(folder, sizeof folder, "%s/Library/Caches/wax/", home);
#else
	const char* caches = getenv("XDG_CACHE_HOME");
	if (caches && *caches) snprintf(folder, sizeof folder, "%s/wax/", caches);
	else snprintf(folder, sizeof folder, "%s/.cache/wax/", home);
#endif
	return folder;
}
// The seeds unpacked in the cache folder (linking.wax), one folder for each version of wax: a run holds its own locked
// until it ends and marks it used now, so the others can tell which are in use and which are old
enum { SEED_KEPT_SECONDS = 3 * 24 * 60 * 60 };
#ifndef _WIN32
// the seed folder at the path held by this run; 0 where there is none, or another run just deleted it
int64_t wax_seed_held(const char* folder) {
	int held = open(folder, O_RDONLY | O_CLOEXEC);
	if (held < 0) return 0;
	if (flock(held, LOCK_SH) || access(folder, F_OK)) return close(held), 0;
	futimens(held, NULL);
	return 1;
}
// whether no run holds the seed folder and none used it lately; it is then renamed, so no run finds half of it
static bool old_seed_renamed(const char* folder, const char* renamed) {
	struct stat found;
	int held = open(folder, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
	if (held < 0) return false;
	bool old = !flock(held, LOCK_EX | LOCK_NB) && !fstat(held, &found) && S_ISDIR(found.st_mode) &&
		time(NULL) - found.st_mtime > SEED_KEPT_SECONDS && !rename(folder, renamed);
	close(held);
	return old;
}
// the cache folder's old seeds deleted; each seed's folder has the name seed-<hash> (build.sh)
void wax_old_seeds_deleted(const char* cache) {
	DIR* listed = opendir(cache);
	if (!listed) return;
	for (struct dirent* entry; (entry = readdir(listed));) {
		char folder[PATH_MAX], renamed[PATH_MAX];
		if (strncmp(entry->d_name, "seed-", strlen("seed-"))) continue;
		snprintf(folder, sizeof folder, "%s%s", cache, entry->d_name);
		snprintf(renamed, sizeof renamed, "%s.old-%s", cache, entry->d_name);
		if (!old_seed_renamed(folder, renamed)) continue;
		pid_t child;
		if (!posix_spawnp(&child, "rm", NULL, NULL, (char*[]){"rm", "-rf", renamed, NULL}, environ)) waitpid(child, NULL, 0);
	}
	closedir(listed);
}
#else
// Windows locks no folder: its seeds stay
int64_t wax_seed_held(const char* folder) { return !access(folder, F_OK); }
void wax_old_seeds_deleted(const char* cache) {}
#endif
// wax's seed folder built into this executable, a tar archive (build.sh --standalone: WAX_SEED its path, WAX_SEED_NAME
// its name), which linking.wax unpacks once into the cache folder; a build without one names none, its seed folder
// beside it
#ifdef WAX_SEED
// The assembler takes the archive in: every clang and gcc has its .incbin, C23's #embed only the newest.
#ifdef __APPLE__
#define SEED_SECTION ".const"
#define SEED_SYMBOL(name) "_" name
#elif defined(_WIN32)
#define SEED_SECTION ".section .rdata,\"dr\""
#define SEED_SYMBOL(name) name
#else
#define SEED_SECTION ".section .rodata"
#define SEED_SYMBOL(name) name
#endif
__asm__(SEED_SECTION "\n"
	".globl " SEED_SYMBOL("seed_archive") "\n" SEED_SYMBOL("seed_archive") ":\n"
	".incbin \"" WAX_SEED "\"\n"
	".globl " SEED_SYMBOL("seed_archive_end") "\n" SEED_SYMBOL("seed_archive_end") ":\n"
	".byte 0\n.text\n");
extern const unsigned char seed_archive[], seed_archive_end[];
const char* wax_seed_name(void) { return WAX_SEED_NAME; }
const unsigned char* wax_seed(void) { return seed_archive; }
int64_t wax_seed_size(void) { return seed_archive_end - seed_archive; }
#else
const char* wax_seed_name(void) { return ""; }
#endif
// when this executable was built (commands.wax version)
const char* wax_built(void) { return __DATE__ " " __TIME__; }
void epoch_ticker_started(int64_t engine) { thread_started(epoch_ticking, (void*)(intptr_t)engine); }
// Ctrl+C while a console line compiles or runs (console.wax) ends the line, never the console: its engine's epoch moves the
// ticks its store has left, past the deadline. The handler looks nothing up, as dlsym is not safe there. A second Ctrl+C
// ends the console, for a line that waits in a C function; so does the first once no line runs, the engine then 0
#include <signal.h>
static void (*epoch_moved)(void*);
static void* line_engine;
static int64_t line_ticks;
static volatile sig_atomic_t line_stopped;
static void line_interrupted(int signal_number) {
	signal(signal_number, SIG_DFL);
	line_stopped = 1;
	for (int64_t i = 0; i < line_ticks; i++) epoch_moved(line_engine);
}
void wax_line_running(int64_t engine, int64_t ticks) {
	epoch_moved = (void (*)(void*))c_function("wasmtime_engine_increment_epoch");
	line_engine = (void*)(intptr_t)engine;
	line_ticks = ticks;
	line_stopped = 0;
	signal(SIGINT, engine ? line_interrupted : SIG_DFL);
}
int64_t wax_line_stopped(void) { return line_stopped; }
// the second (run.wax time_cap_set) ends the whole process once the seconds set are over, wherever the program is, in a C
// function too: what is said goes to stderr, the file is removed and what C still buffers is written out
enum { NO_TIME_CAP = 0, TIME_CAP_STATUS = 1 };
static _Atomic int64_t cap_seconds_left = NO_TIME_CAP;
static char* cap_said = NULL;
static char* cap_file = NULL;
static void* cap_watching(void* given) {
	// (a cap lifted between the two reads counts on below zero: none)
	do sleep(1); while (cap_seconds_left == NO_TIME_CAP || --cap_seconds_left != 0);
	fflush(stdout);
	fprintf(stderr, "%s\n", cap_said);
	unlink(cap_file);
	_exit(TIME_CAP_STATUS);
	return given;
}
void time_cap_lifted(void) { cap_seconds_left = NO_TIME_CAP; }
void time_cap_set(int64_t seconds, const char* said, const char* file) {
	static int watching = 0;
	time_cap_lifted();
	cap_said = strdup(said);
	cap_file = strdup(file);
	cap_seconds_left = seconds;
	if (!watching) { watching = 1; thread_started(cap_watching, NULL); }
}

// What a program under --sandbox may call of C (host_words.wax GRANTED). A pointer it gives is checked: its memory, or
// the texts C gave it, are all it reads and writes; anything else ends the run
#ifdef PROGRAM_HOST_WORD
#include "native/system.h"
enum { ANSWER_LENGTH_BYTES = sizeof(int64_t), CURL_WORDS = 10, SHELL_STATUS_BYTES = 16 };
extern char** environ;
// the last request's answer, its length and then its bytes, till the program has copied it
static char* request_answer = NULL;
static size_t request_answer_size = 0;
static void sandbox_ended(const char* why) {
	fprintf(stderr, "wax: capability denied: %s, which wax --sandbox does not grant\n", why);
	exit(1);
}
// the bytes from `at` to the end of the block of that size, 0 for a place outside it
static size_t bytes_from(const char* at, const char* block, size_t size) {
	return block && (uintptr_t)at >= (uintptr_t)block && (uintptr_t)at - (uintptr_t)block < size ? size - ((uintptr_t)at - (uintptr_t)block) : 0;
}
// the bytes from a place of the calling program's memory to its end
static size_t program_bytes(const void* at) {
	size_t size;
	const char* memory = (const char*)caller_memory(calling, &size);
	return bytes_from(at, memory, size);
}
// the bytes from a place of what C gave the program to its end
static size_t given_bytes(const char* at) {
	size_t options = bytes_from(at, run_options, strlen(run_options) + 1);
	size_t folder = bytes_from(at, library_folder, strlen(library_folder) + 1);
	return options ? options : folder ? folder : bytes_from(at, request_answer, request_answer_size);
}
void* sandbox_copied(void* into, const char* from, size_t count) {
	if (count > program_bytes(into) || count > given_bytes(from)) sandbox_ended("a copy of memory that is not the program's");
	return memcpy(into, from, count);
}
size_t sandbox_length(const char* text, size_t limit) {
	size_t readable = given_bytes(text);
	if (!readable) sandbox_ended("a text that is not the program's");
	return strnlen(text, limit < readable ? limit : readable);
}
void sandbox_freed(void* pointer) {
	if (pointer != request_answer) sandbox_ended("memory freed that is not the program's");
	free(request_answer);
	request_answer = NULL;
}
// a text of the program's memory, which ends in it
static char* program_text(char* text) {
	size_t readable = program_bytes(text);
	if (!readable || strnlen(text, readable) == readable) sandbox_ended("a text that is not the program's");
	return text;
}
// curl run with these words, its output and errors in the file; its exit status, or -1 where it did not start
static int curl_ran(char** words, FILE* output) {
	posix_spawn_file_actions_t actions;
	pid_t child;
	int status = -1;
	posix_spawn_file_actions_init(&actions);
	posix_spawn_file_actions_adddup2(&actions, fileno(output), STDOUT_FILENO);
	posix_spawn_file_actions_adddup2(&actions, fileno(output), STDERR_FILENO);
	bool started = !posix_spawnp(&child, words[0], &actions, NULL, words, environ);
	posix_spawn_file_actions_destroy(&actions);
	if (!started || waitpid(child, &status, 0) < 0) return -1;
	return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}
// a request over http or https, its headers a line each, posting the body when it is one: curl's exit status, a line
// end, and what the URL answered or what curl said, as a length and its bytes. Each text of the program is one word of
// curl's, never an option, and curl reads no settings of the user's
void* sandbox_requested(char* url, char* headers, char* body, int64_t posting) {
	program_text(url), program_text(headers), program_text(body);
	// curl takes other addresses for a file or an option of its own
	if (strncasecmp(url, "http://", 7) && strncasecmp(url, "https://", 8)) sandbox_ended("a request to no address of http:// or https://");
	size_t lines = 1;
	for (const char* c = headers; *c; c++) lines += *c == '\n';
	char* header_text = strdup(headers);
	char** words = calloc(CURL_WORDS + 2 * lines + 5, sizeof *words);
	FILE* output = tmpfile();
	if (!header_text || !words || !output) sandbox_ended("a request without memory or a temporary file");
	char* fixed[CURL_WORDS] = {"curl", "-q", "-sS", "-L", "--fail-with-body", "--proto", "=http,https", "--proto-redir", "=http,https", "--globoff"};
	size_t count = CURL_WORDS;
	memcpy(words, fixed, sizeof fixed);
	char* rest = NULL;
	for (char* line = strtok_r(header_text, "\n", &rest); line; line = strtok_r(NULL, "\n", &rest)) {
		if (*line == '@') sandbox_ended("a header read from a file");
		words[count++] = "-H", words[count++] = line;
	}
	if (posting) words[count++] = "--data-raw", words[count++] = body;
	words[count++] = "--url", words[count++] = url;
	int status = curl_ran(words, output);
	fseek(output, 0, SEEK_END);
	long said = ftell(output);
	if (said < 0) sandbox_ended("a request whose answer cannot be read back");
	size_t size = (size_t)said;
	rewind(output);
	free(request_answer);
	request_answer = malloc(ANSWER_LENGTH_BYTES + SHELL_STATUS_BYTES + size);
	if (!request_answer) sandbox_ended("an answer larger than the memory");
	int64_t length = snprintf(request_answer + ANSWER_LENGTH_BYTES, SHELL_STATUS_BYTES, "%d\n", status);
	length += (int64_t)fread(request_answer + ANSWER_LENGTH_BYTES + length, 1, size, output);
	memcpy(request_answer, &length, ANSWER_LENGTH_BYTES);
	request_answer_size = ANSWER_LENGTH_BYTES + (size_t)length;
	fclose(output), free(words), free(header_text);
	return request_answer;
}
#endif

// the program's `finished()` runs its events, frames and timers (lib/events.wax), as after a module's run (run.wax ended)
void run_finished(w2c_program* program) {
#ifdef PROGRAM_FINISHED
	w2c_program_finished0x280x29(program);
#else
	(void)program;
#endif
}
void run_main(w2c_program* program) {
	w2c_program_main(program);
	run_finished(program);
}
