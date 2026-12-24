# World events  

Public event sources on the internet as wax values: a **feed** gives its events one at a time, as wax data (maps  
from the JSON). No key, no account <!-- notes/world_events.md lists the sources and how each delivers -->.  

```wax
use wikipedia
for edit in changes("enwiki").take(5) { print edit.title + " (" + edit.user + ")" }

use polymarket
print price("some-market-slug")               // the yes price: the crowd's probability, 0 to 1
for m in markets(5) { print m.question }      // the busiest markets today
for p in prices("some-market-slug").take(3) { print p }   // the price now, then each change

use earthquakes
for quake in quakes(4.5).take(3) { print quake.title }   // the day's quakes, then each new one
```

- `feed.next()` gives the next event, ø once a feed ends; `feed.take(n)` the next n as a list. A feed of the live  
  world waits for its events: `take(n)` returns once n came.  
- A source module extends one of three kinds: `Streamed` (server-sent events), `Polled` (items asked  
  again each period, each given once) and `Changes` (a value asked again, given when it changes).  
- `fetch(url, headers)` sends headers with a GET, as `post(url, body, headers)` does with a POST.  

<!-- not yet: `for edit in changes("enwiki") {…}` without take (card for-over-iterator), `on feed {…}` beside timers  
and windows (the event loop), WebSocket sources (Bluesky Jetstream, Polymarket's live order book) and feeds in the  
browser playground (card open-streams-host). -->  
