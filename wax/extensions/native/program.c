// The C entry of a program built with its garbage collected values (build.sh --module): main.c, with the WASI calls such
// a program imports and lib/native/wasi.c lacks: the environment, the opened folders, links, listings, and path_open in
// the folder given.
#define w2c_wasi__snapshot__preview1_path_open path_open_without_folder
#include "main.c"
#undef w2c_wasi__snapshot__preview1_path_open

// The options a wax command gives a run, `name=value` lines (lib/os.wax run_option), for a program run without one.
#define RUN_OPTIONS_VARIABLE "WAX_RUN_OPTIONS"
__attribute__((constructor)) static void run_options_read(void) {
	const char* options = getenv(RUN_OPTIONS_VARIABLE);
	wax_run_options_set(options ? options : "");
}
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include "wasm-rt-gc.h"

// The program's heap: the most MB it may take, where build.sh was given them, and lib/collector.wax's words about it,
// each for the heap of the thread that calls (main.c's are those of a module run through wasmtime).
#ifdef HEAP_LIMIT_MB
__attribute__((constructor)) static void heap_limited(void) { wasm_rt_gc_set_heap_limit((size_t)HEAP_LIMIT_MB << 20); }
#endif
#ifndef PROGRAM_HOST_WORD
void wax_collect(void) { if (wasm_rt_gc_thread_heap()) wasm_rt_gc_collect(wasm_rt_gc_thread_heap()); }
void wax_collecting(int64_t collecting) { if (wasm_rt_gc_thread_heap()) wasm_rt_gc_set_collecting(wasm_rt_gc_thread_heap(), collecting); }
#endif

typedef struct w2c_wasi__snapshot__preview1 wasi_t;
#define WASI(name) w2c_wasi__snapshot__preview1_##name

// The folders a WASI host opens for the program, at these descriptors.
static const struct { int fd; const char* name; } opened_folders[] = {{CURRENT_FOLDER, "."}, {ROOT_FOLDER, "/"}};
enum { FOLDER_COUNT = sizeof opened_folders / sizeof *opened_folders };
enum { FIRST_FREE_DESCRIPTOR = 16 };
enum { DIRENT_BYTES = 24, NAME_LENGTH_AT = 16, KIND_AT = 20 };

extern char** environ;

static uint32_t wasi_error(void) {
	switch (errno) {
		case EACCES: return 2;
		case EBADF: return 8;
		case EEXIST: return 20;
		case EINVAL: return 28;
		case EISDIR: return 31;
		case ELOOP: return 32;
		case ENAMETOOLONG: return 37;
		case ENOENT: return 44;
		case ENOTDIR: return 54;
		case ENOTEMPTY: return 55;
		case EPERM: return 63;
		default: return WASI_FAILED;
	}
}

__attribute__((constructor)) static void open_folders(void) {
	int fds[FOLDER_COUNT];
	for (int i = 0; i < FOLDER_COUNT; i++) {
		int fd = open(opened_folders[i].name, O_RDONLY | O_DIRECTORY);
		fds[i] = fcntl(fd, F_DUPFD, FIRST_FREE_DESCRIPTOR);
		close(fd);
	}
	for (int i = 0; i < FOLDER_COUNT; i++) {
		if (dup2(fds[i], opened_folders[i].fd) < 0) { perror("open_folders"); exit(1); }
		close(fds[i]);
	}
}

static const char* folder_name(uint32_t fd) {
	for (int i = 0; i < FOLDER_COUNT; i++) if ((uint32_t)opened_folders[i].fd == fd) return opened_folders[i].name;
	return NULL;
}
uint32_t WASI(fd_prestat_get)(wasi_t* wasi, uint32_t fd, uint32_t given) {
	const char* name = folder_name(fd);
	if (!name) return WASI_BAD_FOLDER;
	store32(wasi, given, 0);
	store32(wasi, given + 4, (uint32_t)strlen(name));
	return 0;
}
uint32_t WASI(fd_prestat_dir_name)(wasi_t* wasi, uint32_t fd, uint32_t path, uint32_t length) {
	const char* name = folder_name(fd);
	if (!name) return WASI_BAD_FOLDER;
	if (length < strlen(name)) return WASI_NAME_TOO_LONG;
	memcpy(at(wasi, path), name, strlen(name));
	return 0;
}

uint32_t WASI(environ_sizes_get)(wasi_t* wasi, uint32_t count, uint32_t size) {
	uint32_t variables = 0, bytes = 0;
	for (; environ[variables]; variables++) bytes += (uint32_t)strlen(environ[variables]) + 1;
	store32(wasi, count, variables);
	store32(wasi, size, bytes);
	return 0;
}
uint32_t WASI(environ_get)(wasi_t* wasi, uint32_t variables, uint32_t buffer) {
	for (uint32_t i = 0; environ[i]; i++) {
		uint32_t length = (uint32_t)strlen(environ[i]) + 1;
		store32(wasi, variables + 4 * i, buffer);
		memcpy(at(wasi, buffer), environ[i], length);
		buffer += length;
	}
	return 0;
}

// The name of these bytes of the memory, in this buffer; an empty one is the folder.
static const char* path_name(wasi_t* wasi, uint32_t path, uint32_t length, char name[PATH_MAX + 1]) {
	if (length > PATH_MAX) return NULL;
	memcpy(name, at(wasi, path), length);
	name[length] = 0;
	return length ? name : ".";
}
uint32_t WASI(path_open)(wasi_t* wasi, uint32_t folder, uint32_t lookup, uint32_t path, uint32_t length, uint32_t open_flags,
	uint64_t rights, uint64_t inherited, uint32_t flags, uint32_t opened) {
	(void)lookup, (void)inherited;
	char buffer[PATH_MAX + 1];
	const char* name = path_name(wasi, path, length, buffer);
	if (!name) return WASI_NAME_TOO_LONG;
	int access = (rights & RIGHT_WRITE) && !(open_flags & OPEN_DIRECTORY) ? ((rights & RIGHT_READ) ? O_RDWR : O_WRONLY) : O_RDONLY;
	int how = access | ((open_flags & OPEN_CREATE) ? O_CREAT : 0) | ((open_flags & OPEN_TRUNCATE) ? O_TRUNC : 0) |
		((open_flags & OPEN_EXCLUSIVE) ? O_EXCL : 0) | ((open_flags & OPEN_DIRECTORY) ? O_DIRECTORY : 0) | ((flags & FILE_APPEND) ? O_APPEND : 0);
	int fd = openat((int)folder, name, how, 0666);
	if (fd < 0) return wasi_error();
	store32(wasi, opened, (uint32_t)fd);
	return 0;
}
uint32_t WASI(path_readlink)(wasi_t* wasi, uint32_t folder, uint32_t path, uint32_t length, uint32_t target, uint32_t room, uint32_t used) {
	char buffer[PATH_MAX + 1];
	const char* name = path_name(wasi, path, length, buffer);
	if (!name) return WASI_NAME_TOO_LONG;
	ssize_t bytes = readlinkat((int)folder, name, (char*)at(wasi, target), room);
	if (bytes < 0) return wasi_error();
	store32(wasi, used, (uint32_t)bytes);
	return 0;
}

uint32_t WASI(path_rename)(wasi_t* wasi, uint32_t folder, uint32_t path, uint32_t length, uint32_t new_folder, uint32_t new_path, uint32_t new_length) {
	char buffer[PATH_MAX + 1], new_buffer[PATH_MAX + 1];
	const char* name = path_name(wasi, path, length, buffer);
	const char* new_name = path_name(wasi, new_path, new_length, new_buffer);
	if (!name || !new_name) return WASI_NAME_TOO_LONG;
	return renameat((int)folder, name, (int)new_folder, new_name) ? wasi_error() : 0;
}

static uint8_t entry_kind(uint8_t kind) {
	switch (kind) {
		case DT_BLK: return 1;
		case DT_CHR: return 2;
		case DT_DIR: return 3;
		case DT_REG: return 4;
		case DT_SOCK: return 6;
		case DT_LNK: return 7;
		default: return 0;
	}
}
// The entries from `cookie` on, each cut at the end of the buffer as WASI has it.
uint32_t WASI(fd_readdir)(wasi_t* wasi, uint32_t fd, uint32_t buffer, uint32_t length, uint64_t cookie, uint32_t used) {
	int copy = openat((int)fd, ".", O_RDONLY | O_DIRECTORY);
	DIR* folder = copy < 0 ? NULL : fdopendir(copy);
	if (!folder) return wasi_error();
	uint32_t filled = 0;
	uint64_t position = 0;
	for (struct dirent* entry; filled < length && (entry = readdir(folder)); ) {
		if (position++ < cookie) continue;
		uint8_t bytes[DIRENT_BYTES + sizeof entry->d_name] = {0};
		uint32_t name_length = (uint32_t)strlen(entry->d_name);
		uint64_t inode = entry->d_ino;
		memcpy(bytes, &position, sizeof position);
		memcpy(bytes + sizeof position, &inode, sizeof inode);
		memcpy(bytes + NAME_LENGTH_AT, &name_length, sizeof name_length);
		bytes[KIND_AT] = entry_kind(entry->d_type);
		memcpy(bytes + DIRENT_BYTES, entry->d_name, name_length);
		uint32_t size = DIRENT_BYTES + name_length, room = length - filled;
		uint32_t copied = size < room ? size : room;
		memcpy(at(wasi, buffer + filled), bytes, copied);
		filled += copied;
	}
	closedir(folder);
	store32(wasi, used, filled);
	return 0;
}

// a program of tasks lets others run: tasks.c begins and awaits its jobs
#ifdef PROGRAM_TASKS
#include "tasks.c"
uint32_t WASI(sched_yield)(wasi_t* wasi) { task_asked(wasi->program); return 0; }
#else
uint32_t WASI(sched_yield)(wasi_t* wasi) { (void)wasi; return 0; }
#endif
