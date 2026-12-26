"""For each function the checker refuses: the operations of its forms and the refused functions it calls."""
import re, sys, collections
forms=open(sys.argv[1]).read(); said=open(sys.argv[2]).read()
no=set(re.findall(r"^  not (.*)$",said,re.M)); yes=set(re.findall(r"^  (?!not )(.*\(.*)$",said,re.M))
def bare(n): return re.sub(r"\d+#\d+ ","",re.sub(r" \d+ \d+:\d+","",n)).replace(" (","(",1).replace(" -> ø","")
def key(n):
    n=re.sub(r"\d+#\d+ ","",re.sub(r" \d+ \d+:\d+","",n)); 
    d=0
    n=n.replace(" (","(",1).replace(" -> ø","")
    out="";i=0
    while i<len(n):
        c=n[i]
        if d==0 and n[i:i+4]==" -> ": out+=" → "; i+=4; continue
        if c=="-" and n[i+1:i+2]==">": out+="->"; i+=2; continue
        if c in "(<": d+=1
        if c in ")>": d-=1
        out+=c; i+=1
    return out
ops=collections.Counter()
for line in forms.splitlines():
    m=re.match(r'\s*\[?⟨"([^"]*)", \[[^\]]*\], (.*)⟩',line)
    if not m: continue
    k=key(m[1])
    if k in yes: continue
    body=m[2]
    prims=sorted(set(re.findall(r'\.prim "([^"]*)"',body))); others=sorted(set(re.findall(r'\.other "([^"]*)"',body)))
    calls=sorted({key(c) for c in re.findall(r'\.call "([^"]*)"',body)}-yes)
    extra=[w for w in ("shared","share","get","apply","function","listed","fits") if "."+w+" " in body]
    print(("- " if k in no else "? ")+k,"|",",".join(prims),"|",";".join(calls),"|",",".join(extra),"|",",".join(others))
    for p in prims: ops[p]+=1
print(ops.most_common(60))
