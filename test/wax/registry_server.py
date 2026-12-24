"""A git server over https for test_packages.sh: `registry_server.py <folder of bare repositories> <certificate>` serves
them through git's own http-backend on a free port of this machine, which it prints."""
import http.server
import os
import ssl
import subprocess
import sys

repositories, certificate = sys.argv[1:]
BACKEND = os.path.join(subprocess.check_output(["git", "--exec-path"], text=True).strip(), "git-http-backend")


class Repositories(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"  # an answer ends by its length: a git with OpenSSL takes a closed connection as an error

    def do_GET(self):
        path, _, query = self.path.partition("?")
        size = int(self.headers.get("Content-Length", 0))
        environment = {"GIT_PROJECT_ROOT": repositories, "GIT_HTTP_EXPORT_ALL": "1", "PATH_INFO": path,
                       "QUERY_STRING": query, "REQUEST_METHOD": self.command, "CONTENT_LENGTH": str(size),
                       "CONTENT_TYPE": self.headers.get("Content-Type", ""),
                       "HTTP_CONTENT_ENCODING": self.headers.get("Content-Encoding", ""),
                       "GIT_PROTOCOL": self.headers.get("Git-Protocol", "")}
        answer = subprocess.run([BACKEND], input=self.rfile.read(size), env=os.environ | environment, stdout=subprocess.PIPE).stdout
        head, _, body = answer.partition(b"\r\n\r\n")
        fields = dict(line.split(": ", 1) for line in head.decode().split("\r\n")) | {"Content-Length": str(len(body))}
        self.send_response(int(fields.pop("Status", "200").split()[0]))
        for name, value in fields.items():
            self.send_header(name, value)
        self.end_headers()
        self.wfile.write(body)

    do_POST = do_GET

    def log_message(self, *_):
        pass


server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Repositories)
context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
context.load_cert_chain(certificate)
server.socket = context.wrap_socket(server.socket, server_side=True)
print(server.server_port, flush=True)
server.serve_forever()
