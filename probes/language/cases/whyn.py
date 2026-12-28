import re
s=open('look.out').read()
s=re.sub(r'\d+#\d+ | \d+ \d+:\d+','',s)
seen=set()
for p in re.split(r'(?=FUNCTION )',s)[1:]:
    ls=p.split('\n')
    if ls[0] in seen: continue
    seen.add(ls[0])
    print(ls[0]); print('\n'.join(x[:330] for x in ls[1:3]))
