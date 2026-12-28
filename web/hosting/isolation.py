#!/usr/bin/env python3
"""Run by test_hosting.py in a program's unit in wax's place: what the unit alone, without wax's sandbox, lets a program do.
The arguments are <host>:<port> addresses; the answer to each request is JSON."""
import json
import os
import socket
import sys


def tried(work):
    try:
        return work()
    except (OSError, MemoryError) as error:
        return f"refused: {type(error).__name__} {error}"


def reached(address):
    host, _, port = address.rpartition(":")
    with socket.create_connection((host.strip("[]"), int(port)), timeout=4):
        return "reached"


def written(path):
    with open(path, "w") as file:
        file.write("x")
    os.unlink(path)
    return "written"


def report():
    return {
        "addresses": {address: tried(lambda: reached(address)) for address in sys.argv[1:]},
        "unix": tried(lambda: socket.socket(socket.AF_UNIX) and "opened"),
        "written": {path: tried(lambda: written(path)) for path in ("/etc/x", "/usr/x", "/var/lib/wax-lambda/x", "own.txt")},
        "seen": {path: tried(lambda: sorted(os.listdir(path))) for path in ("/home", "/root", "/var/lib/wax-lambda/programs/worker", "/var/lib/wax-lambda-data/worker", "/var/lib/private/wax-lambda-data/worker")},
        "root": os.getuid() == 0,
    }


for line in sys.stdin.buffer:
    mark, length = line.split()
    sys.stdin.buffer.read(int(length))
    body = json.dumps(report()).encode()
    answer = b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\r\n" + body
    sys.stdout.buffer.write(mark + b" %d\n" % len(answer) + answer)
    sys.stdout.buffer.flush()
