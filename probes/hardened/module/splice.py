#!/usr/bin/env python3
"""Put a rewritten wax section into a compiled module: splice.py <module> <section> <out>"""
import sys

def leb_read(data, at):
    value = shift = 0
    while True:
        byte = data[at]; at += 1
        value |= (byte & 127) << shift; shift += 7
        if byte < 128: return value, at

def leb(value):
    out = bytearray()
    while True:
        byte = value & 127; value >>= 7
        out.append(byte | (128 if value else 0))
        if not value: return bytes(out)

module, section, target = sys.argv[1:]
data, body = open(module, "rb").read(), open(section, "rb").read()
at, out, changed = 8, bytearray(data[:8]), 0
while at < len(data):
    start = at
    size, inside = leb_read(data, at + 1)
    end = inside + size
    if data[at] == 0:
        length, name = leb_read(data, inside)
        if data[name:name + length] == b"wax":
            content = data[inside:name + length] + body
            out += b"\0" + leb(len(content)) + content
            changed += 1; at = end; continue
    out += data[start:end]; at = end
assert changed == 1
open(target, "wb").write(out)
