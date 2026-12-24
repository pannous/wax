#!/usr/bin/env bash
# wax, the new compiler, compiles a program to a wasm module that runs.
# Run it with bash test/wax/test_hello.sh; its modules run on the native wax on PATH
source "$(dirname "$0")/compile.sh"

check "print a text" "$(ran hello 'print "Hello"')" "Hello"
check "statements run in order" "$(ran lines 'print "a"
print "b"')" "a
b"
# a form refused by a later stage still names the line the program wrote it on
check "a refusal names the user's line" "$(ran later 'print "a"
x: int = "b"' | grep -o 'line [0-9]*:[0-9]*')" "line 2:1"
# `full name` is refused where it could be the class or full(name) (wiki/class.md "Names of several words")
check "a class's words that are a call too are refused" "$(ran two_readings 'class full name { given: text }
full(x) := x
name = "a"
print full name' | grep -o 'the class full-name, or full(name)')" "the class full-name, or full(name)"
# a program's value is shown, as warp shows it (warp's notes/self_hosting.md "Value layout": an int is an i64)
check "a program's int value is shown" "$(ran int '40000000000')" "40000000000"
check "a negative int" "$(ran negative '-3')" "-3"
check "the value is the last statement's" "$(ran last 'print "a"
7')" "a
7"
check "a list set as another item type is the last statement's value" "$(ran last_list 'xs: list<any> = [1, 2]
ys: list<int> = xs')" "[1, 2]"
# every kind of literal has its wasm value: a char, a text, ø, a float, then an int shown
check "literals of every kind run" "$(ran kinds "'a'
\"text\"
ø
-2.5
7")" "7"
# statements on one line, separated by `;`, run as the program's own lines do
check "statements separated by ;" "$(ran semicolons 'x = 1; y = 2
x + y')" "3"
# print takes any value and prints its text (warp-supervisor's decision 2026-11-22: a library overload)
check "print takes any value" "$(ran print_any 'print 1 + 2')" "3"
# an assert, `check` its alias, shows nothing as the last statement (wiki/assert.md)
check "a script may end with an assert" "$(ran asserted 'print "a"
check 2 > 1')" "a"
check "a list nothing was put in and a call that gives nothing are printed and shown" "$(ran unsettled 'xs = []
print xs
r = print "a"
print r
r')" "[]
a
ø
ø"
exit $((failures > 0))
