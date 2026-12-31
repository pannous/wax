"""A web server whose answers break off: /<n>/<name> is cut after CUT_BYTES of its CONTENT the first n times it is
asked for, and whole from then on. It writes its port to the file named as its argument."""
import collections
import http.server
import sys

CONTENT = b"whole content of the file\n"
CUT_BYTES = 5
asked = collections.Counter()


class CutOff(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        asked[self.path] += 1
        cut = asked[self.path] <= int(self.path.split("/")[1])
        self.send_response(200)
        self.send_header("Content-Length", str(len(CONTENT)))
        self.end_headers()
        self.wfile.write(CONTENT[:CUT_BYTES] if cut else CONTENT)

    def log_message(self, *_):
        pass


server = http.server.HTTPServer(("127.0.0.1", 0), CutOff)
with open(sys.argv[1], "w") as port_file:
    port_file.write(str(server.server_port))
server.serve_forever()
