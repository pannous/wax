# URLs and addresses  

URLs read into their parts and written back, relative references resolved, query strings and percent-encoding as RFC  
3986 writes them; IP addresses and a pragmatic e-mail check.  

```wax
use url
```

`parse_url(t)` gives a Url: its scheme, user, password, host, port, path, query and fragment. A part the URL lacks is  
empty, its port 0, and an IPv6 host has no brackets. `url_text(u)` writes the parts back, and  
`resolve_url(base, reference)` resolves a reference against the page it came from. `url_encode` percent-encodes a  
text's UTF-8 bytes, everything but letters, digits and `-_.~`; `url_decode` reads either case of hex back and keeps a  
`%` without two hex digits. `query_map` reads a query into a map (`+` is a space there), `query_text` writes a map as  
one.  

`ip_bytes` gives an address's bytes, 4 for IPv4 and 16 for IPv6, empty for a text that is no address. IPv4 is the  
strict dotted quad: no leading zeros. `ip_text` writes an address in its canonical form, the longest run of zero  
groups as `::`. `cidr_contains(network, address)` says whether a network holds an address of its family. `is_email`  
checks local@domain: dot-atoms before the @, two or more labels of letters, digits and inner hyphens after it.  

## Examples  

```wax
parse_url("https://u:p@example.com:8080/a?q=1#top").port
```
→ `8080`  

```wax
resolve_url "http://a/b/c/d;p?q" "../g"
```
→ `http://a/b/g`  

```wax
query_map "a=1&b=x+y"
```
→ `{a: "1", b: "x y"}`  

```wax
url_encode "Grüße, 100%"
```
→ `Gr%C3%BC%C3%9Fe%2C%20100%25`  

```wax
ip_text "2001:0db8:0000:0000:0000:0000:0000:0001"
```
→ `2001:db8::1`  

```wax
cidr_contains "10.0.0.0/8" "10.2.3.4"
```
→ `yes`  

Source: [lib/url.wax](https://github.com/pannous/wax/blob/main/lib/url.wax). Back to the [[library reference|library-reference]].  
