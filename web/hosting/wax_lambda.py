#!/usr/bin/env python3
"""wax-lambda: hosted Wax programs (`wax deploy`, lib/lambda), behind a web server that ends TLS and hands over

- <domain>/native/…: POST /native/deploy?name=x with the program's WebAssembly module, or &program=<its bytes> with the
  library's module after it, as the playground sends them; DELETE /native/deploy?name=x, both
  with the session of the hosting's GitHub login (its /me says whose it is), and GET /native/ask?domain=…, whether a
  certificate may be issued: only for a program's name;
- <name>.<domain>/…: the program's answer.

A program runs in its unit, wax-lambda@.service, started by its first request and stopped when nobody asks. Requests and
answers go through two pipes in its folder, as lib/lambda/answers.wax reads and writes them. This daemon never compiles,
loads or runs a module, and never writes a login down.
"""
import argparse
import collections
import http.server
import ipaddress
import json
import os
import re
import secrets
import select
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

MAX_PROGRAMS = 100  # each one's share of the disk (wax-lambda@.service), 16 MB, fits the installer's 2 GB
MAX_PROGRAMS_PER_USER = 5
MAX_MODULE_BYTES = 4 << 20  # the program and its library together
MAX_REQUEST_BYTES = 1 << 20
MAX_ANSWER_BYTES = 16 << 20
MAX_REQUESTS = 128  # at once over all programs, so their bodies stay far below the daemon's memory
MAX_REQUESTS_PER_CLIENT = 16  # of those, so one client never takes them all
NETWORK_BITS = {4: 32, 6: 64}  # of an address, one client's: a whole IPv6 network belongs to one
MAX_WAITING = 32  # requests of one program at once, the one it answers included
LOG_BYTES = 8192  # of what a program prints, the last kept
START_SECONDS = 60
ANSWER_SECONDS = 30
IDLE_SECONDS = 900
IDLE_LOOKS_SECONDS = 5
ALIVE_SECONDS = 0.5  # between two looks whether a silent program still runs
CERTIFICATE_TRIES = 6  # the web server gets a new name's certificate at its first request, which fails meanwhile
CERTIFICATE_PAUSE = 5
# a WebAssembly module's first bytes: magic and version. A precompiled one is an ELF file
MODULE_START = b"\0asm\x01\0\0\0"
SESSION = re.compile(r"^Bearer warp\.[A-Za-z0-9_.-]+$")  # the hosting's own session: a GitHub token is refused unread
NAME_PATTERN = re.compile(r"^[a-z0-9]([a-z0-9-]{0,25}[a-z0-9])?$")
DEPLOY = "/native/deploy"
ANYONE = "anyone"
ASK = "/native/ask"
UNIT = "wax-lambda@{}.service"
REMOVAL = "wax-lambda-removal@{}.service"
MODULES = "modules"  # a deploy's folder, exchanged as one; the program's unit reads it (wax-lambda@.service)
ARRIVING = "arriving"
PREVIOUS = "previous"
PROGRAM = "program.wasm"
LIBRARY = "library.wasm"  # the name the playground's program imports it by (web/playground/worker.js)
# a page of any origin may send a program: what it needs is the session, which no browser adds by itself
FROM_PAGES = {"access-control-allow-origin": "*", "access-control-allow-methods": "POST, DELETE", "access-control-allow-headers": "authorization, content-type"}
ASKED = "asked"
ANSWERED = "answered"
AGENT = "wax-lambda"
HOP_HEADERS = {"connection", "keep-alive", "transfer-encoding", "upgrade", "proxy-connection", "te", "trailer", "content-length"}


class Refusal(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


def systemctl(verb, name, unit=UNIT):
    ran = subprocess.run(["systemctl", verb, unit.format(name)], capture_output=True, text=True)
    if ran.returncode and verb != "is-active":
        print(f"systemctl {verb} {name}: {ran.stderr.strip()}", file=sys.stderr, flush=True)
    return ran


class Guests:
    """the clients whose requests are being answered, each with a share of the whole"""

    def __init__(self):
        self.lock = threading.Lock()
        self.requests = collections.Counter()

    def enter(self, client):
        with self.lock:
            if self.requests[client] >= MAX_REQUESTS_PER_CLIENT:
                raise Refusal(429, "too many requests at once from your address: try again")
            if self.requests.total() >= MAX_REQUESTS:
                raise Refusal(503, "too many requests at once: try again")
            self.requests[client] += 1

    def leave(self, client):
        with self.lock:
            self.requests[client] -= 1
            self.requests += collections.Counter()  # a client without requests is forgotten


class Program:
    """a program's unit and the pipes to it; it answers one request at a time"""

    def __init__(self, folder, name):
        self.name = name
        self.folder = folder
        self.lock = threading.Lock()
        self.waiting = threading.BoundedSemaphore(MAX_WAITING)
        self.pipes = None
        self.log = b""
        self.asked_at = 0.0

    def path(self, file):
        return os.path.join(self.folder, file)

    def start(self):
        self.stop()
        self.log = b""
        for pipe in (ASKED, ANSWERED):
            if os.path.exists(self.path(pipe)):
                os.unlink(self.path(pipe))
            os.mkfifo(self.path(pipe), 0o600)
        # both ends are held here, so the unit's start waits for nobody
        self.pipes = [os.open(self.path(pipe), os.O_RDWR | os.O_NONBLOCK) for pipe in (ASKED, ANSWERED)]
        started = systemctl("start", self.name)
        if started.returncode:
            self.stop()
            raise Refusal(502, f"{self.name} does not start")

    def stop(self):
        systemctl("stop", self.name)
        for pipe in self.pipes or []:
            os.close(pipe)
        self.pipes = None

    def runs(self):
        return systemctl("is-active", self.name).stdout.strip() in ("active", "activating")

    def said(self):
        return self.log.decode(errors="replace").strip() or "it stopped without a word"

    def ready(self, pipe, writing, until):
        """waits until the pipe takes or gives bytes; a program that ended or takes too long is stopped"""
        while True:
            if any(select.select([] if writing else [pipe], [pipe] if writing else [], [], ALIVE_SECONDS)):
                return
            if not self.runs():
                self.stop()
                raise Refusal(502, f"{self.name} stopped")
            if time.monotonic() > until:
                self.stop()
                raise Refusal(504, f"{self.name} took over {ANSWER_SECONDS} s")

    def answer(self, request, seconds=ANSWER_SECONDS):
        """the program's answer to an HTTP request, both as bytes"""
        if not self.waiting.acquire(blocking=False):
            raise Refusal(503, f"{self.name} has too many requests waiting")
        try:
            with self.lock:
                self.asked_at = time.monotonic()
                if self.pipes is None or not self.runs():
                    self.start()
                    seconds = START_SECONDS
                return self.exchanged(request, time.monotonic() + seconds)
        finally:
            self.waiting.release()

    def exchanged(self, request, until):
        asked, answered = self.pipes
        mark = secrets.token_hex(16).encode()
        rest = mark + b" %d\n" % len(request) + request
        while rest:
            self.ready(asked, True, until)
            rest = rest[os.write(asked, rest):]
        got = b""
        start = -1
        while True:
            try:
                self.ready(answered, False, until)
            except Refusal:
                self.log = (self.log + got)[-LOG_BYTES:]
                raise
            got += os.read(answered, 65536)
            if start < 0:
                start = got.find(mark + b" ")
                if start < 0:  # what it prints, all but a mark's first half
                    self.log = (self.log + got[:-len(mark)])[-LOG_BYTES:]
                    got = got[-len(mark):]
                    continue
                self.log = (self.log + got[:start])[-LOG_BYTES:]
                got, start = got[start:], 0
            line, ended, body = got.partition(b"\n")
            if not ended:
                continue
            length = line[len(mark) + 1:]
            if not re.fullmatch(rb"[0-9]{1,9}", length) or int(length) > MAX_ANSWER_BYTES:
                self.stop()
                raise Refusal(502, f"{self.name} answered over {MAX_ANSWER_BYTES >> 20} MB")
            if len(body) >= int(length):
                return body[:int(length)]


def modules_sent(body, program_bytes):
    """the modules of a deploy by the names they are kept under: the program, then its library where the program's bytes are counted"""
    if program_bytes is None:
        return {PROGRAM: body}
    if not re.fullmatch(r"[0-9]{1,9}", program_bytes):
        raise Refusal(400, "program is the bytes of the program's module, its library after it")
    return {PROGRAM: body[:int(program_bytes)], LIBRARY: body[int(program_bytes):]}


class Hosting:
    """the programs, their names and owners"""

    def __init__(self, options):
        self.options = options
        self.names_file = os.path.join(options.state, "names.json")
        self.folder = os.path.join(options.state, "programs")
        os.makedirs(self.folder, exist_ok=True)
        self.lock = threading.Lock()
        self.programs = {}
        self.deploying = collections.defaultdict(threading.Lock)
        for name in self.names():
            systemctl("stop", name)

    def names(self):
        try:
            with open(self.names_file) as file:
                return json.load(file)
        except FileNotFoundError:
            return {}

    def save(self, table):
        with open(self.names_file + ".new", "w") as file:
            json.dump(table, file, indent=1)
        os.replace(self.names_file + ".new", self.names_file)

    def user(self, authorization):
        """{id, login} of the session's owner, as the hosting's /me says"""
        if not SESSION.match(authorization or ""):
            raise Refusal(401, "log in with GitHub first")
        request = urllib.request.Request(self.options.identity, headers={"authorization": authorization, "user-agent": AGENT})
        try:
            with urllib.request.urlopen(request, timeout=10) as reply:
                who = json.load(reply)
                who = {"id": who["id"], "login": who["login"]}
        except urllib.error.HTTPError:
            raise Refusal(401, "log in with GitHub again")
        except (OSError, ValueError, KeyError):
            raise Refusal(502, "the login cannot be checked now")
        if self.options.users != ANYONE and who["id"] not in self.options.users:
            raise Refusal(403, f"{who['login']} is not among the accounts that may deploy here")
        if who["id"] in self.blocked():
            raise Refusal(403, f"{who['login']} is blocked here")
        return who

    def blocked(self):
        """the numbers of the accounts the server's owner blocked, one on a line, read anew each time"""
        try:
            with open(self.options.blocked) as file:
                return {int(line) for line in file.read().split() if line.isdigit()}
        except FileNotFoundError:
            return set()

    def shown(self, name):
        """whether the name has a program people may see: one of an account that is not blocked"""
        entry = self.names().get(name)
        return entry is not None and entry["owner"] not in self.blocked()

    def program(self, name):
        with self.lock:
            if not self.shown(name):
                raise Refusal(404, f"no program {name}")
            if name not in self.programs:
                self.programs[name] = Program(os.path.join(self.folder, name), name)
            program = self.programs[name]
        if not os.path.exists(program.path(MODULES)):
            raise Refusal(404, f"{name} is kept for its owner, who has deployed no program there")
        return program

    def claim(self, name, who):
        """the name made the user's, unless it is; whether it is new"""
        with self.lock:
            table = self.names()
            entry = table.get(name)
            if entry and entry["owner"] != who["id"]:
                raise Refusal(403, f"{name} belongs to someone else")
            if entry:
                return False
            if len(table) >= MAX_PROGRAMS:
                raise Refusal(507, f"{MAX_PROGRAMS} programs are hosted already")
            if sum(other["owner"] == who["id"] for other in table.values()) >= MAX_PROGRAMS_PER_USER:
                raise Refusal(403, f"{MAX_PROGRAMS_PER_USER} programs per user: remove one first")
            table[name] = {"owner": who["id"], "login": who["login"]}
            self.save(table)
            return True

    def deploy(self, name, modules, who):
        if not NAME_PATTERN.match(name or ""):
            raise Refusal(400, "a name is lower-case letters, digits and dashes, at most 27")
        if not all(module.startswith(MODULE_START) for module in modules.values()):
            raise Refusal(415, "a program is sent as a WebAssembly module, as wax deploy does")
        with self.deploying[name]:
            new = self.claim(name, who)
            folder = os.path.join(self.folder, name)
            current, arriving, previous = (os.path.join(folder, each) for each in (MODULES, ARRIVING, PREVIOUS))
            shutil.rmtree(arriving, ignore_errors=True)
            os.makedirs(arriving)
            for file, module in modules.items():
                with open(os.path.join(arriving, file), "wb") as out:
                    out.write(module)
            had = os.path.exists(current)
            if had:
                shutil.rmtree(previous, ignore_errors=True)
                os.replace(current, previous)
            os.replace(arriving, current)
            program = self.program(name)
            with program.lock:
                program.stop()
            try:
                program.answer(f"GET / HTTP/1.1\r\nHost: {name}.{self.options.domain}\r\n\r\n".encode())
            except Refusal as refusal:
                message = f"the program does not answer ({refusal}): {program.said()}"
                with program.lock:
                    program.stop()
                shutil.rmtree(current)
                if had:
                    os.replace(previous, current)
                elif new:
                    self.forget(name)
                raise Refusal(400, message)
            shutil.rmtree(previous, ignore_errors=True)
        url = f"https://{name}.{self.options.domain}"
        return {"url": url, "name": name, **({} if self.certified(url) else {"certificate": "pending"})}

    def certified(self, url):
        """asks for the page until the web server has the certificate, so the first click works"""
        for _ in range(CERTIFICATE_TRIES if self.options.certificates else 0):
            try:
                urllib.request.urlopen(urllib.request.Request(url, headers={"user-agent": AGENT}), timeout=ANSWER_SECONDS).close()
                return True
            except urllib.error.HTTPError:
                return True  # the program answered, over TLS
            except OSError:
                time.sleep(CERTIFICATE_PAUSE)
        return False

    def remove(self, name, who):
        with self.deploying[name]:
            entry = self.names().get(name)
            if not entry:
                raise Refusal(404, f"no program {name}")
            if who["id"] not in (entry["owner"], self.options.owner):
                raise Refusal(403, f"{name} belongs to someone else")
            self.forget(name)
        return {"removed": name}

    def forget(self, name):
        """the program, its files and its name gone: the name's next owner starts empty"""
        with self.lock:
            program = self.programs.pop(name, None) or Program(os.path.join(self.folder, name), name)
            with program.lock:
                program.stop()
            if systemctl("start", name, REMOVAL).returncode:
                raise Refusal(500, f"the files of {name} are not removed, so its name stays")
            shutil.rmtree(program.folder, ignore_errors=True)
            table = self.names()
            table.pop(name, None)
            self.save(table)

    def stop_idle(self):
        while True:
            time.sleep(IDLE_LOOKS_SECONDS)
            for program in list(self.programs.values()):
                unwanted = time.monotonic() - program.asked_at > IDLE_SECONDS or not self.shown(program.name)
                if program.pipes and unwanted and program.lock.acquire(blocking=False):
                    try:
                        program.stop()
                    finally:
                        program.lock.release()

    def name_of(self, host):
        host = (host or "").split(":")[0].lower()
        suffix = "." + self.options.domain
        return host[:-len(suffix)] if host.endswith(suffix) else None


class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = AGENT
    sys_version = ""
    timeout = ANSWER_SECONDS
    hosting = None
    guests = Guests()

    def log_message(self, form, *arguments):
        """no request is logged: its headers and address may hold a login"""

    def body(self, most):
        length = self.headers.get("content-length") or "0"
        if self.headers.get("transfer-encoding") or not re.fullmatch(r"[0-9]{1,12}", length):
            raise Refusal(411, "a request says its length")
        if int(length) > most:
            raise Refusal(413, f"over {most >> 20} MB")
        return self.rfile.read(int(length))

    def reply(self, status, fields):
        data = json.dumps(fields).encode()
        self.send_response(status)
        self.send_header("content-type", "application/json")
        for key, value in FROM_PAGES.items() if urllib.parse.urlsplit(self.path).path == DEPLOY and not self.hosting.name_of(self.headers.get("host")) else ():
            self.send_header(key, value)
        self.send_header("content-length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def handle_any(self):
        try:
            client = self.client()
            self.guests.enter(client)
            try:
                self.answered()
            finally:
                self.guests.leave(client)
        except Refusal as refusal:
            self.close_connection = True  # a body left unread would be read as the next request
            self.reply(refusal.status, {"error": str(refusal)})

    def client(self):
        """the network the request comes from: the web server in front names its address last, before it only what the client says"""
        address = ",".join(self.headers.get_all("x-forwarded-for") or [self.client_address[0]]).split(",")[-1].strip()
        try:
            return ipaddress.ip_network((address, NETWORK_BITS[ipaddress.ip_address(address).version]), strict=False)
        except ValueError:
            raise Refusal(400, "the web server in front names no address in X-Forwarded-For")

    def answered(self):
        name = self.hosting.name_of(self.headers.get("host"))
        if name:
            return self.program_answer(name)
        url = urllib.parse.urlsplit(self.path)
        query = dict(urllib.parse.parse_qsl(url.query))
        if url.path == ASK:
            return self.reply(200 if self.hosting.shown(self.hosting.name_of(query.get("domain"))) else 404, {})
        if url.path == DEPLOY and self.command == "OPTIONS":
            return self.reply(200, {})
        if url.path == DEPLOY and self.command in ("POST", "DELETE"):
            who = self.hosting.user(self.headers.get("authorization"))
            if self.command == "POST":
                return self.reply(200, self.hosting.deploy(query.get("name"), modules_sent(self.body(MAX_MODULE_BYTES), query.get("program")), who))
            return self.reply(200, self.hosting.remove(query.get("name"), who))
        raise Refusal(404, f"no {url.path} here")

    def program_answer(self, name):
        body = self.body(MAX_REQUEST_BYTES)
        headers = [f"{key}: {value}" for key, value in self.headers.items() if key.lower() not in HOP_HEADERS]
        head = [f"{self.command} {self.path} HTTP/1.1", *headers, f"Content-Length: {len(body)}"]
        answer = self.hosting.program(name).answer("\r\n".join(head).encode("latin-1") + b"\r\n\r\n" + body)
        head, _, data = answer.partition(b"\r\n\r\n")
        status, *lines = head.decode("latin-1").split("\r\n")
        words = status.split(" ")
        if len(words) < 2 or not re.fullmatch(r"[2-5][0-9][0-9]", words[1]):
            raise Refusal(502, f"{name} answered no HTTP")
        self.send_response(int(words[1]))
        for line in lines:
            key, colon, value = line.partition(":")
            if colon and re.fullmatch(r"[A-Za-z0-9-]+", key) and key.lower() not in HOP_HEADERS and "\n" not in value:
                self.send_header(key, value.strip())
        self.send_header("content-length", str(len(data)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    do_GET = do_POST = do_PUT = do_PATCH = do_DELETE = do_OPTIONS = do_HEAD = handle_any


class Server(http.server.ThreadingHTTPServer):
    request_queue_size = MAX_REQUESTS  # connections not taken yet: past it the web server in front tries again a second later


def users_listed(words):
    """the numbers of the GitHub accounts that may deploy; a login's name can pass to someone else, its number cannot"""
    return ANYONE if words == ANYONE else {int(word) for word in words.split(",")}


def options_given():
    options = argparse.ArgumentParser(description="hosted Wax programs")
    options.add_argument("--port", type=int, default=8891, help="the port on 127.0.0.1 the web server hands requests to")
    options.add_argument("--domain", required=True, help="programs answer at <name>.<domain>")
    options.add_argument("--identity", required=True, help="the login's /me, which says whose session it is")
    options.add_argument("--users", required=True, type=users_listed, help=f"who may deploy: numbers of GitHub accounts, 1,2,3, or {ANYONE}")
    options.add_argument("--owner", type=int, help="the number of the GitHub account that may remove anybody's program")
    options.add_argument("--blocked", default="/etc/wax-lambda/blocked", help="a file of numbers of GitHub accounts, one on a line, that deploy nothing and whose programs stop")
    options.add_argument("--state", default="/var/lib/wax-lambda", help="where names and modules are kept")
    options.add_argument("--no-certificates", dest="certificates", action="store_false", help="ask for no page over TLS after a deploy")
    given = options.parse_args()
    if not re.match(r"^(https://|http://127\.0\.0\.1:)", given.identity):
        options.error("--identity is an https address: a session is sent there")
    return given


if __name__ == "__main__":
    given = options_given()
    Handler.hosting = Hosting(given)
    threading.Thread(target=Handler.hosting.stop_idle, daemon=True).start()
    server = Server(("127.0.0.1", given.port), Handler)
    print(f"{AGENT} on 127.0.0.1:{given.port}, programs at *.{given.domain}", file=sys.stderr, flush=True)
    server.serve_forever()
