#!/usr/bin/env python3
"""web/hosting/test_hosting.py: the installed hosting asked as people ask it (install.sh --domain hosted.test --identity
http://127.0.0.1:9000/me --users 1,2 --no-certificates), as root on a Linux machine of its own (.github/workflows/hosting.yml). Programs
go there by `wax deploy`; the login and the web server in front are stand-ins here, so the test carries no real login."""
import concurrent.futures
import http.client
import http.server
import json
import os
import pathlib
import pwd
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

HERE = pathlib.Path(__file__).resolve().parent
WORKER = HERE.parent.parent / "samples/servers/worker.wax"
DOMAIN = "hosted.test"
DAEMON = ("127.0.0.1", 8891)
FRONT = ("127.0.0.1", 9000)
SERVICE_PORT = 9555
SEED = pathlib.Path("/usr/lib/wax/wax-seed")
PAGE_IMPORTS = HERE.parent / "playground/imports.js"
WEB = "1.1.1.1:443"
OTHER_PORT = "1.1.1.1:853"
MAX_REQUESTS = 128
MAX_REQUESTS_PER_CLIENT = 16
DATA = pathlib.Path("/var/lib/private/wax-lambda-data")
UNIT = "wax-lambda@{}.service"
OTHER_UNIT = "cron.service"
SLICE = "wax-programs.slice"
BLOCKED = pathlib.Path("/etc/wax-lambda/blocked")
people = {"warp.alice": {"id": 1, "login": "alice"}, "warp.bob": {"id": 2, "login": "bob"}, "warp.carol": {"id": 3, "login": "carol"}}
logging_in = "warp.alice"
seen_authorizations = []
windows_told = []
failed = []


def check(name, got, expected=True):
    right = expected(got) if callable(expected) else got == expected
    print(f"{'✓' if right else '✗'} {name}" + ("" if right else f": got {got!r}" + ("" if callable(expected) else f", expected {expected!r}")), flush=True)
    if not right:
        failed.append(name)


def daemon_asked(method, path, host, body=None, headers=None):
    connection = http.client.HTTPConnection(*DAEMON, timeout=120)
    connection.request(method, path, body=body, headers={"Host": host, **(headers or {})})
    answer = connection.getresponse()
    return answer.status, answer.read(), dict(answer.getheaders())


def asked(name, path, method="GET", body=None, headers=None):
    status, data, _ = daemon_asked(method, path, f"{name}.{DOMAIN}", body, headers)
    return status, data.decode()


class Front(http.server.BaseHTTPRequestHandler):
    """the hosting's login, answering as whoever logs in now, and the web server handing /native to the daemon"""

    def log_message(self, form, *arguments):
        pass

    def answered(self, status, data):
        self.send_response(status)
        self.send_header("content-length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_any(self):
        path = urllib.parse.urlsplit(self.path).path
        authorization = self.headers.get("authorization", "")
        if path == "/ticket" and self.command == "POST":
            query = dict(urllib.parse.parse_qsl(urllib.parse.urlsplit(self.path).query))
            windows_told.append({field: said for field, said in query.items() if field != "ticket"})
            return self.answered(200, b'{"stored": true}')
        if path == "/ticket":
            fields = {"login": {"warpHosting": {"session": logging_in, "login": people[logging_in]["login"]}}}
            return self.answered(200, json.dumps(fields).encode())
        if path == "/me":
            seen_authorizations.append(authorization)
            who = people.get(authorization.removeprefix("Bearer "))
            return self.answered(200 if who else 401, json.dumps(who or {"error": "log in"}).encode())
        body = self.rfile.read(int(self.headers.get("content-length") or 0))
        status, data, _ = daemon_asked(self.command, self.path, DOMAIN, body, {"Authorization": authorization})
        self.answered(status, data)

    do_GET = do_POST = do_DELETE = do_any


def deploy(home, *words):
    ran = subprocess.run(["wax", "deploy", *words, "--address", f"http://{FRONT[0]}:{FRONT[1]}"] if words[0] == "--remove" else
                         ["wax", "deploy", "--address", f"http://{FRONT[0]}:{FRONT[1]}", *words],
                         env={**os.environ, "HOME": str(home)}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return ran.returncode, ran.stdout


def sent(name, module, session="warp.alice"):
    status, data, _ = daemon_asked("POST", f"/native/deploy?name={name}", DOMAIN, module, {"Authorization": f"Bearer {session}"})
    return status, json.loads(data).get("error", "")


def shown(name, *properties):
    said = subprocess.run(["systemctl", "show", UNIT.format(name), *[f"-p{each}" for each in properties]], capture_output=True, text=True).stdout
    return dict(line.split("=", 1) for line in said.splitlines())


def user_of(name):
    """the number of the user a running program's process has on the machine"""
    status = pathlib.Path(f"/proc/{shown(name, 'MainPID')['MainPID']}/status").read_text()
    return int(re.search(r"^Uid:\s+(\d+)", status, re.M).group(1))


def own_addresses():
    said = subprocess.run(["ip", "-o", "addr", "show"], capture_output=True, text=True).stdout
    addresses = [line.split()[3].split("/")[0] for line in said.splitlines()]
    return [address for address in addresses if not address.startswith("fe80")]


def listening():
    """a service of this machine on every address, as a server's own ones are"""
    server = socket.create_server(("::", SERVICE_PORT), family=socket.AF_INET6, dualstack_ipv6=True)

    def answers():
        while True:
            client, _ = server.accept()
            client.recv(4096)
            client.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 6\r\nConnection: close\r\n\r\nsecret")
            client.close()
    threading.Thread(target=answers, daemon=True).start()


def written_address(address):
    return f"[{address}]" if ":" in address else address


def programs_answer(home, other):
    global logging_in
    status, said = deploy(home, str(WORKER))
    check("wax deploy logs in and prints the program's address", (status, said.splitlines()[-1]), (0, f"https://worker.{DOMAIN}"))
    check("the login's window is told the program's address", windows_told, [{"program": f"https://worker.{DOMAIN}"}])
    check("the program answers at its address", asked("worker", "/"), lambda got: got[0] == 200 and "hello" in got[1])
    check("a value is answered as JSON", asked("worker", "/square/7"), (200, '{"n":7,"square":49}'))
    check("its variables last between requests", [asked("worker", "/visits")[1] for _ in range(3)], ["1", "2", "3"])
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        counts = list(pool.map(lambda _: asked("worker", "/visits")[1], range(32)))
    check("requests at once are each answered once", sorted(map(int, counts)), list(range(4, 36)))
    check("no route is 404", asked("worker", "/none")[0], 404)
    check("the login is kept where only its user reads it", [oct(file.stat().st_mode & 0o777) for file in (home / ".config/wax/logins").iterdir()], ["0o600"])
    status, said = deploy(home, str(WORKER))
    check("deployed again without a login, it starts anew", (status, "log in" in said, asked("worker", "/visits")[1]), (0, False, "1"))
    logging_in = "warp.bob"
    check("another's name is refused", deploy(other, "--name", "worker", str(WORKER)), lambda got: got[0] != 0 and "belongs to someone else" in got[1])
    check("the login's window is told the refusal", windows_told[1:], lambda told: len(told) == 1 and "belongs to someone else" in told[0].get("error", ""))
    check("nor removed by another", deploy(other, "--remove", "worker"), lambda got: got[0] != 0 and "belongs to someone else" in got[1])
    check("an account that is not listed deploys nothing", sent("carols", b"\0asm\x01\0\0\0", "warp.carol"), lambda got: got[0] == 403 and "not among the accounts" in got[1])
    check("a certificate is allowed for a program's name alone", [daemon_asked("GET", f"/native/ask?domain={name}.{DOMAIN}", DOMAIN)[0] for name in ("worker", "other")], [200, 404])
    away = subprocess.run(["wax", "deploy", "--address", "http://example.com", str(WORKER)], env={**os.environ, "HOME": str(home)}, capture_output=True, text=True)
    check("no login goes over an unencrypted address", away.returncode != 0 and "only over https://" in away.stdout + away.stderr)


def uploads_refused():
    module = pathlib.Path("/usr/lib/wax/wax-seed").glob("*.cwasm")
    check("a precompiled module is refused", sent("native", next(module).read_bytes()[:4000000]), lambda got: got[0] == 415)
    check("so is a source", sent("native", b"get \"/\" { 1 }"), lambda got: got[0] == 415)
    check("a broken module is refused with its reason", sent("broken", b"\0asm\x01\0\0\0broken"), lambda got: got[0] == 400 and "does not answer" in got[1])
    check("a GitHub token is refused and passed to nobody", (sent("native", b"\0asm\x01\0\0\0", "gho_0123456789")[0], any("gho_" in each for each in seen_authorizations)), (401, False))
    check("a name that is a path is refused", sent("..%2Fetc", b"\0asm\x01\0\0\0")[0], 400)
    check("a refused program keeps no name", daemon_asked("GET", f"/native/ask?domain=broken.{DOMAIN}", DOMAIN)[0], 404)


def page_modules(folder):
    """the program and its library as the playground's Deploy sends them (worker.js hostedModules), renamed by the page's own function"""
    source = folder / "paged.wax"
    source.write_text(f'use "{SEED}/lib/lambda/answers.wax"\nuse "{WORKER}"\nroutes_answered()\n')
    subprocess.run(["wax", "build", "--wasm", "--trim=none", str(source)], check=True)
    renaming = f"""const fs = require("fs"); require("vm").runInThisContext(fs.readFileSync("{PAGE_IMPORTS}", "utf8"));
        const program = new Uint8Array(fs.readFileSync("{folder}/paged.mod.wasm")), library = importDescriptors(program).find(entry => entry.module.startsWith("types-")).module;
        fs.writeFileSync("{folder}/program.wasm", importsRenamed(program, name => name === library ? "library.wasm" : name)); console.log(library);"""
    library = subprocess.run(["node", "-e", renaming], check=True, capture_output=True, text=True).stdout.strip()
    return (folder / "program.wasm").read_bytes(), (SEED / library).read_bytes()


def page_deploys(folder):
    program, library = page_modules(folder)

    def deployed(modules, name="paged"):
        status, data, headers = daemon_asked("POST", f"/native/deploy?name={name}&program={len(modules[0])}", DOMAIN, b"".join(modules), {"Authorization": "Bearer warp.alice", "Origin": "https://page.test"})
        return status, json.loads(data).get("error", ""), headers.get("access-control-allow-origin")
    status, _, headers = daemon_asked("OPTIONS", "/native/deploy?name=paged", DOMAIN)
    check("a page may send a program with its login", (status, headers.get("access-control-allow-origin"), "authorization" in headers.get("access-control-allow-headers", "")), (200, "*", True))
    check("a program comes with its library", deployed([program, library]), (200, "", "*"))
    check("and answers", asked("paged", "/square/7"), (200, '{"n":7,"square":49}'))
    peak = int(shown("paged", "MemoryPeak")["MemoryPeak"])
    print(f"its first start took {peak >> 20} MB of {len(program) >> 10} KB and {len(library) >> 10} KB")
    check("a new one that does not start is refused", deployed([program, b"\0asm\x01\0\0\0broken"])[0], 400)
    check("and the program before it answers, with the library it had", asked("paged", "/visits"), (200, "1"))
    check("a program without the library it needs is told so", sent("alone", program), lambda got: got[0] == 400 and "library.wasm" in got[1])
    check("a word this machine's wax lacks is named", deployed([program.replace(b"fd_write", b"fd_wrote"), library], "lacking"), lambda got: got[0] == 400 and "fd_wrote" in got[1])
    check("both count towards the limit", daemon_asked("POST", f"/native/deploy?name=paged&program={len(program)}", DOMAIN, headers={"Authorization": "Bearer warp.alice", "Content-Length": str((4 << 20) + 1)})[0], 413)
    check("the program is removed with its library", deploy(folder.parent / "alice", "--remove", "paged")[0], 0)


def limits_hold(home):
    status, said = deploy(home, "--name", "probe", str(HERE / "probe.wax"))
    check("the probe is deployed", (status, said.splitlines()[-1]), (0, f"https://probe.{DOMAIN}"))
    check("letters of every kind come through, and what it prints does not", asked("probe", "/names"), (200, "Grüße"))
    body = "ü€\n" * 20000
    check("a long body comes through whole", asked("probe", "/echo", "POST", body.encode()) == (200, body))
    check("a body over the limit is refused", asked("probe", "/echo", "POST", b"x" * (2 << 20))[0], 413)
    check("the program starts no process", asked("probe", "/run")[1] if asked("probe", "/run")[0] == 200 else "refused", lambda got: "refused" in got)
    fetched = lambda url: asked("probe", "/fetch?url=" + urllib.parse.quote(url, safe=""))[1]
    check("it reaches the web by name", fetched("https://example.com/"), lambda got: "Example Domain" in got)
    first = next(address for address in own_addresses() if re.match(r"^10\.|^172\.|^192\.168\.", address))
    names = [f"127.0.0.1.nip.io:{SERVICE_PORT}", f"{first}.nip.io:{SERVICE_PORT}"]
    outside = [subprocess.run(["curl", "-s", "-m", "10", f"http://{name}/"], capture_output=True, text=True).stdout for name in names]
    check("outside the unit the names of private addresses answer", outside, ["secret", "secret"])
    names.append(f"127.0.0.2:{SERVICE_PORT}")
    check("inside it neither they nor an address of this machine say anything", [fetched(f"http://{name}/") for name in names], lambda got: not any("secret" in each for each in got))

    asked("probe", "/visits")
    began = time.monotonic()
    check("a request without an end is given up", asked("probe", "/spin")[0], 504)
    check("after half a minute", time.monotonic() - began, lambda took: 25 < took < 45)
    check("and the program answers the next", asked("probe", "/visits"), (200, "1"))
    check("a program out of memory stops", asked("probe", "/grow")[0], lambda got: got in (500, 502))
    check("and answers the next", asked("probe", "/visits")[0], 200)
    check("a program whose share of the disk is full stops", asked("probe", "/fill")[0], 502)
    files = sum(file.stat().st_size for file in (DATA / "probe").iterdir())
    check("its files end at its share", files >> 20, lambda size: 8 <= size <= 16)
    check("and it answers the next", asked("probe", "/visits")[0], 200)
    check("the other program still answers", asked("worker", "/")[0], 200)
    users = [0, pwd.getpwnam("wax-lambda").pw_uid, user_of("worker"), user_of("probe")]
    check("each program has a user of its own, neither root nor the daemon's", users, lambda got: len(set(got)) == len(got))
    check("the unit's limits are set", shown("probe", "MemoryMax", "CPUQuotaPerSecUSec", "TasksMax"), {"MemoryMax": str(192 << 20), "CPUQuotaPerSecUSec": "500ms", "TasksMax": "64"})


def programs_share_a_limit():
    """the common limit set so low for a moment that one growing program passes it, below its own"""
    slice_shown = lambda *properties: subprocess.run(["systemctl", "show", SLICE, "--value", *[f"-p{each}" for each in properties]], capture_output=True, text=True).stdout.split()
    memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    check("the programs run in one slice", [shown(name, "Slice")["Slice"] for name in ("worker", "probe")], [SLICE] * 2)
    check("which takes 40% of the machine's memory", int(slice_shown("MemoryMax")[0]) / memory, lambda share: 0.39 < share < 0.41)
    asked("worker", "/")
    asked("probe", "/visits")
    used = int(slice_shown("MemoryCurrent")[0])
    subprocess.run(["systemctl", "set-property", "--runtime", SLICE, f"MemoryMax={used + (16 << 20)}"], check=True)
    check("past the common limit a program stops", asked("probe", "/grow")[0], 502)
    events = pathlib.Path("/sys/fs/cgroup", slice_shown("ControlGroup")[0].lstrip("/"), "memory.events").read_text()
    check("stopped by the common limit", int(re.search(r"^oom (\d+)", events, re.M).group(1)), lambda count: count > 0)
    check("the machine's services and the daemon run on", [subprocess.run(["systemctl", "is-active", "--quiet", unit]).returncode for unit in (OTHER_UNIT, "wax-lambda.service")], [0, 0])
    subprocess.run(["systemctl", "revert", SLICE], check=True)
    check("and the programs answer again", [asked("worker", "/")[0], asked("probe", "/visits")[0]], [200, 200])


def unit_alone_holds():
    """the program's unit with a plain process in wax's place, so nothing but the unit holds it"""
    addresses = [f"{written_address(address)}:{SERVICE_PORT}" for address in own_addresses() + ["127.0.0.2", "0.0.0.0", "169.254.169.254"]]
    settings = pathlib.Path(f"/etc/systemd/system/{UNIT.format('probe')}.d")
    settings.mkdir(exist_ok=True)
    (settings / "isolation.conf").write_text(f"[Service]\nBindReadOnlyPaths={HERE / 'isolation.py'}:/opt/isolation.py\nExecStart=\nExecStart=/usr/bin/python3 -I /opt/isolation.py {' '.join(addresses)} {WEB} {OTHER_PORT}\n")
    subprocess.run(["systemctl", "daemon-reload"], check=True)
    subprocess.run(["systemctl", "stop", UNIT.format("probe")], check=True)
    status, said = asked("probe", "/")
    report = json.loads(said) if status == 200 else {"failed": said}
    print(json.dumps(report, indent=1))
    reached = report.get("addresses", {})
    check("the unit alone reaches the web", reached.pop(WEB, None), "reached")
    socket.create_connection(("1.1.1.1", 853), timeout=10).close()  # which this machine reaches
    check("on the web's ports alone", reached.pop(OTHER_PORT, None), lambda got: "refused" in str(got))
    check("and no address of this machine or beside it", reached, lambda got: got and all("refused" in each for each in got.values()))
    check("no unix socket", report.get("unix"), lambda got: "refused" in str(got))
    check("it writes in its own folder alone", {path: said.split(":")[0] for path, said in report.get("written", {}).items()}, {"/etc/x": "refused", "/usr/x": "refused", "/var/lib/wax-lambda/x": "refused", "own.txt": "written"})
    check("it sees no home and no file of another program", report.get("seen"), lambda got: got and all("refused" in str(each) for each in got.values()))
    check("it is neither root nor the daemon's user", report.get("user"), lambda got: got not in (None, 0, pwd.getpwnam("wax-lambda").pw_uid))
    (settings / "isolation.conf").unlink()
    subprocess.run(["systemctl", "daemon-reload"], check=True)
    subprocess.run(["systemctl", "stop", UNIT.format("probe")], check=True)


def daemon_reaches_its_units_alone():
    def refused(*words):
        ran = subprocess.run(["runuser", "-u", "wax-lambda", "--", "systemctl", "--no-ask-password", *words], capture_output=True, text=True)
        return ran.returncode != 0 and "enied" in ran.stderr
    check("the daemon's user starts and stops no other unit", [refused(verb, OTHER_UNIT) for verb in ("stop", "start")], [True, True])


def flood_is_refused():
    """as many requests at once as one client may have, then as the daemon takes, each promising a body that never comes"""
    client = lambda number: {"X-Forwarded-For": f"10.9.9.9, 203.0.113.{number}"}  # what the client says itself, then the web server
    daemon = lambda: subprocess.run(["systemctl", "show", "wax-lambda.service", "-pMainPID"], capture_output=True, text=True).stdout
    before = daemon()
    waiting = []

    def slow_requests(count, number):
        for _ in range(count):
            waiting.append(socket.create_connection(DAEMON))
            forwarded = client(number)["X-Forwarded-For"]
            waiting[-1].sendall(f"POST /echo HTTP/1.1\r\nHost: worker.{DOMAIN}\r\nX-Forwarded-For: {forwarded}\r\nContent-Length: 1000000\r\n\r\n".encode())

    slow_requests(MAX_REQUESTS_PER_CLIENT, 0)
    time.sleep(2)
    check("a client with its share of requests open is told to wait", asked("worker", "/", headers=client(0))[0], 429)
    check("the other clients are answered", asked("worker", "/", headers=client(1))[0], 200)
    for number in range(1, MAX_REQUESTS // MAX_REQUESTS_PER_CLIENT):
        slow_requests(MAX_REQUESTS_PER_CLIENT, number)
    time.sleep(2)  # once, as the daemon gives a silent request up after half a minute
    check("past the common limit of requests the next is told to wait", asked("worker", "/", headers=client(99))[0], 503)
    for each in waiting:
        each.close()
    time.sleep(2)
    check("the flood over, the program answers", asked("worker", "/")[0], 200)
    check("and the daemon was never restarted", daemon(), before)


def anyone_deploys(home):
    """the hosting opened to anyone, alice its owner: carol, whom nobody listed, comes, is removed and is blocked"""
    global logging_in
    subprocess.run([str(HERE / "install.sh"), "--domain", DOMAIN, "--identity", f"http://{FRONT[0]}:{FRONT[1]}/me", "--users", "anyone", "--owner", "1", "--no-certificates"], check=True, stdout=subprocess.DEVNULL)
    logging_in = "warp.carol"
    address = (0, f"https://carols.{DOMAIN}")
    deployed = lambda: (lambda status, said: (status, said.splitlines()[-1]))(*deploy(home, "--name", "carols", str(WORKER)))
    check("opened to anyone, a new account logs in and deploys", deployed(), address)
    logging_in = "warp.alice"
    check("the server's owner removes anybody's program", (deploy(home.parent / "alice", "--remove", "carols")[0], asked("carols", "/")[0]), (0, 404))
    check("its author may deploy it again", deployed(), address)
    BLOCKED.write_text("3\n")
    check("a blocked account's program is gone at once", asked("carols", "/")[0], 404)
    time.sleep(12)
    check("and stopped", shown("carols", "ActiveState")["ActiveState"], "inactive")
    check("it deploys nothing", deploy(home, "--name", "more", str(WORKER)), lambda got: got[0] != 0 and "carol is blocked" in got[1])
    check("the others' programs answer", asked("worker", "/")[0], 200)
    BLOCKED.write_text("")
    check("no longer blocked, it answers again", asked("carols", "/")[0], 200)
    check("and its author removes it", deploy(home, "--remove", "carols")[0], 0)


def names_go(home):
    global logging_in
    subprocess.run(["systemctl", "restart", "wax-lambda.service"], check=True)
    for _ in range(40):
        try:
            daemon_asked("GET", "/native/ask", DOMAIN)
            break
        except OSError:
            time.sleep(0.25)
    check("after a restart the program answers again", asked("worker", "/")[0], 200)
    files = lambda: subprocess.run(f"ls {DATA}", shell=True, capture_output=True, text=True).stdout.split()
    check("each program has a folder", {"probe", "worker"} <= set(files()))
    shutil.rmtree(home / ".config")
    logging_in = "warp.alice"
    check("a program is removed", [deploy(home, "--remove", name)[0] for name in ("probe", "worker")], [0, 0])
    check("the login's window is told of the removal", windows_told[-1].get("error", ""), lambda told: "probe is removed" in told)
    check("with its files", [name for name in files() if name != "lost+found"], [])
    check("and its address", asked("worker", "/")[0], 404)
    journal = subprocess.run(["journalctl", "-u", "wax-lambda*", "--no-pager"], capture_output=True, text=True).stdout
    state = subprocess.run("grep -rl 'warp\\.alice\\|warp\\.bob' /var/lib/wax-lambda /etc/wax-lambda", shell=True, capture_output=True, text=True).stdout
    check("no login is in the journal or the daemon's files", ("warp.alice" in journal, state), (False, ""))


if __name__ == "__main__":
    front = http.server.ThreadingHTTPServer(FRONT, Front)
    threading.Thread(target=front.serve_forever, daemon=True).start()
    listening()
    with tempfile.TemporaryDirectory() as homes:
        alice, bob, carol = homes_made = [pathlib.Path(homes, name) for name in ("alice", "bob", "carol")]
        for home in homes_made:
            home.mkdir()
        programs_answer(alice, bob)
        uploads_refused()
        paged = pathlib.Path(homes, "paged")
        paged.mkdir()
        page_deploys(paged)
        limits_hold(alice)
        programs_share_a_limit()
        unit_alone_holds()
        daemon_reaches_its_units_alone()
        flood_is_refused()
        anyone_deploys(carol)
        names_go(alice)
    print(f"{len(failed)} checks failed" if failed else "every check passed")
    sys.exit(bool(failed))
