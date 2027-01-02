// scripts/lib/fuel.c with a second call, given_compiled: what an edit costs the compiler that waits for it
// fuel.c: runs a wasm module's main under wasmtime and prints the wasm operators it executed, the same on any load
// (scripts/fuel.sh builds and runs it): fuel <module> <guest name>=<folder>… -- <arguments…>. The module sees each folder
// by its guest name only, the first its current one, as the length of a path is work too
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wasm.h>
#include <wasi.h>
#include <wasmtime.h>
void warp_config_gc_heap_initial_size_set(wasm_config_t*, uint64_t);
void warp_config_wasm_stack_set(wasm_config_t*, size_t);
#define FUEL (1ull << 62)
#define HEAP_BYTES 3221225472ull
#define STACK_BYTES (256u << 20)
static void stopped(const char* what, wasmtime_error_t* error, wasm_trap_t* trap) {
	wasm_byte_vec_t said = {0, NULL};
	if (error) wasmtime_error_message(error, &said); else if (trap) wasm_trap_message(trap, &said); else return;
	fprintf(stderr, "%s: %.*s\n", what, (int)said.size, said.data);
	exit(1);
}
// every clock tells the operators run so far, so --stage-costs counts each stage by them and no run depends on the time
static wasm_trap_t* clocked(void* env, wasmtime_caller_t* caller, const wasmtime_val_t* given, size_t n, wasmtime_val_t* results, size_t m) {
	wasmtime_context_t* context = wasmtime_caller_context(caller); wasmtime_extern_t memory; uint64_t left = 0;
	wasmtime_context_get_fuel(context, &left); uint64_t used = FUEL - left;
	if (wasmtime_caller_export_get(caller, "memory", 6, &memory)) memcpy(wasmtime_memory_data(context, &memory.of.memory) + given[2].of.i32, &used, 8);
	results[0].kind = WASMTIME_I32; results[0].of.i32 = 0; return NULL;
}
int main(int count, char** given) {
	wasm_config_t* config = wasm_config_new();
	wasmtime_config_wasm_gc_set(config, true);
	wasmtime_config_wasm_function_references_set(config, true);
	wasmtime_config_wasm_exceptions_set(config, true);
	wasmtime_config_wasm_tail_call_set(config, true);
	wasmtime_config_consume_fuel_set(config, true);
	warp_config_gc_heap_initial_size_set(config, HEAP_BYTES);
	warp_config_wasm_stack_set(config, STACK_BYTES);
	wasm_engine_t* engine = wasm_engine_new_with_config(config);
	FILE* file = fopen(given[1], "rb");
	if (!file) { perror(given[1]); return 1; }
	fseek(file, 0, SEEK_END); size_t size = ftell(file); rewind(file);
	uint8_t* bytes = malloc(size); if (fread(bytes, 1, size, file) != size) return 1;
	wasmtime_module_t* module; stopped("module", wasmtime_module_new(engine, bytes, size, &module), NULL);
	wasmtime_store_t* store = wasmtime_store_new(engine, NULL, NULL);
	wasmtime_context_t* context = wasmtime_store_context(store);
	stopped("fuel", wasmtime_context_set_fuel(context, FUEL), NULL);
	wasi_config_t* wasi = wasi_config_new();
	wasi_config_inherit_stdout(wasi); wasi_config_inherit_stderr(wasi);
	int at = 2;
	for (; at < count && strcmp(given[at], "--"); at++) {
		char* folder = strchr(given[at], '=');
		if (!folder) { fprintf(stderr, "no folder in %s\n", given[at]); return 1; }
		*folder++ = 0;
		if (!wasi_config_preopen_dir(wasi, folder, given[at], true)) { fprintf(stderr, "cannot open %s\n", folder); return 1; }
	}
	if (at == count) { fprintf(stderr, "no arguments after --\n"); return 1; }
	wasi_config_set_argv(wasi, count - at - 1, (const char**)given + at + 1);
	stopped("wasi", wasmtime_context_set_wasi(context, wasi), NULL);
	wasmtime_linker_t* linker = wasmtime_linker_new(engine);
	stopped("wasi", wasmtime_linker_define_wasi(linker), NULL);
	wasmtime_linker_allow_shadowing(linker, true);
	wasm_functype_t* clock = wasm_functype_new_3_1(wasm_valtype_new_i32(), wasm_valtype_new_i64(), wasm_valtype_new_i32(), wasm_valtype_new_i32());
	stopped("clock", wasmtime_linker_define_func(linker, "wasi_snapshot_preview1", 22, "clock_time_get", 14, clock, clocked, NULL, NULL), NULL);
	wasm_trap_t* trap = NULL; wasmtime_instance_t instance;
	stopped("instance", wasmtime_linker_instantiate(linker, context, module, &instance, &trap), trap);
	wasmtime_extern_t entry; stopped("start", NULL, trap);
	if (!wasmtime_instance_export_get(context, &instance, "main", 4, &entry)) { fprintf(stderr, "no main\n"); return 1; }
	wasmtime_val_t results[4];
	wasm_functype_t* type = wasmtime_func_type(context, &entry.of.func);
	stopped("main", wasmtime_func_call(context, &entry.of.func, NULL, 0, results, wasm_functype_results(type)->size, &trap), trap);
	uint64_t waited; wasmtime_context_get_fuel(context, &waited);
	if (wasmtime_instance_export_get(context, &instance, "given_compiled", 14, &entry)) {
		fprintf(stderr, "waiting: %.0f M operators\n", (FUEL - waited) / 1e6);
		wasm_functype_t* given_type = wasmtime_func_type(context, &entry.of.func);
		stopped("given", wasmtime_func_call(context, &entry.of.func, NULL, 0, results, wasm_functype_results(given_type)->size, &trap), trap);
		uint64_t ended; wasmtime_context_get_fuel(context, &ended);
		fprintf(stderr, "edit: %.0f M operators\n", (waited - ended) / 1e6);
	}
	uint64_t left; wasmtime_context_get_fuel(context, &left);
	printf("%.2f G operators\n", (FUEL - left) / 1e9);
}
