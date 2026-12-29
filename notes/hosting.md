# Hosting of Wax programs  

`wax deploy app.wax` puts a program's routes at `https://<name>.lambda.pannous.com`; `wax deploy --remove <name>` takes  
them away. The command is lib/lambda/command.wax, the service is web/hosting.  

## The way of a program  

1. `wax deploy` compiles it on the author's machine into one module, with the loop that answers its routes  
   (lib/lambda/answers.wax). The server never compiles Wax: a small program takes over 2 GB to compile and 85 MB to run.  
2. It sends the module with the session of the hosting's GitHub login. The login asks GitHub for no rights; its session  
   is kept in `~/.config/wax/logins/<service>`, a file for each service, read by curl itself, so no process list shows it.  
   It goes over https alone, and no redirect is followed. A GitHub token is refused by the service without being passed on.  
   The playground's "Deploy to pannous.com" sends what the page's compiler gives, the program and the library it was compiled  
   with, one after the other (`&program=<bytes of the program>`). The server keeps both under names of its own, exchanges  
   them together, and its own library is never used for them, so the page's version always fits itself.  
3. The daemon (wax_lambda.py) asks the login's `/me` whose session it is, takes a WebAssembly module and nothing else, and  
   starts the program's unit, wax-lambda@.service. `wax --sandbox` turns the module into machine code in there.  
4. Each request goes through a named pipe into the program's standard input, `<mark> <bytes>` and the bytes; the answer  
   comes out of its standard output the same way. The mark is new for each request; what else is printed is the log.  

A program answers one request at a time, 32 may wait. It starts at its first request, keeps its variables while it  
runs, and stops after 15 minutes without a request. A failed deploy leaves the program that was there before.  

## What holds a program  

- Two layers, each enough alone: `wax --sandbox` (no process, no C, no file outside its folder) and the unit.  
- Network: the unit denies all of 127.0.0.0/8, ::1, the private and link-local ranges and each address of the machine,  
  with no exception; the pipes need none. The installer writes the machine's addresses, so none is in the repository. The filter sees  
  packets, so a public name of a private address is refused as well. Names are looked up at a public resolver.  
- Ports: 80 and 443 alone, and the resolvers' (wax-programs.nft). systemd puts the programs' slice into the rule's set, and  
  without the rule no program starts. `nft flush ruleset` on the server takes it away: restart wax-programs-ports after it.  
- 192 MB of memory (a 64 MB heap), half a processor, 64 tasks, 30 s for an answer (60 s for the first, which starts it), 1 MB  
  asked, 16 MB answered, modules of 4 MB together.  
- All programs together: 40% of the machine's memory and one processor (wax-programs.slice). Past it the kernel stops the  
  program that holds the most, never another service of the machine; it starts again at its next request.  
- Disk: 16 MB each, on a filesystem of a fixed size, so the server's own disk never fills. A program whose share is full stops at  
  its next write and starts again at the next request.  
- A user of its own, `wax_<name>`, never the daemon's; so a name has at most 27 letters.  
- 128 requests at once over all programs, 16 of them from one client (an IPv4 address, an IPv6 network of 64 bits); the next is  
  answered 503, or 429 to that client, so neither a flood nor one client's slow requests keep the others out.  
- 100 programs, whose shares of the disk fit the 2 GB together, 5 for each user. Few run at once: one nobody asks stops.  
- A removed program: wax-lambda-removal@.service stops it and deletes its folder; its name is free only once that succeeded.  

## The server  

Linux with systemd 258 or newer, wax's package, python3, curl, nft. As root in a copy of web/hosting:  

    ./install.sh --domain lambda.pannous.com --identity <the login's /me> --users <numbers of GitHub accounts>  

Only the listed accounts deploy; `--users anyone` opens it to all: whoever has a GitHub account, as the login itself keeps no list. An account is listed by its number (`gh api users/<login>  
--jq .id`), as a login's name can pass to someone else.  

The web server in front ends TLS and hands `<domain>/native/…` and `*.<domain>` to 127.0.0.1:8891 with the Host header kept and the  
client's address last in X-Forwarded-For, which clients are told apart by; it asks  
`/native/ask?domain=…` before it gets a certificate for a name.  

## The server's owner  

`--owner <number>` names the account that removes anybody's program: `wax deploy --remove <name>`. An account is blocked by its  
number on a line of `/etc/wax-lambda/blocked`: it deploys nothing, its programs are gone at once and stop within seconds, and  
come back when the line goes. `/var/lib/wax-lambda/names.json` says whose each program is. Neither needs a restart.  

## Tests  

`.github/workflows/hosting.yml` installs it on a Linux machine with a systemd as new as the server's and asks it as people do  
(web/hosting/test_hosting.py): deploys, answers, refusals and each limit reached once. isolation.py runs in a program's unit  
in wax's place, so the unit is tested without the sandbox.  
