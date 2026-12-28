"""one function of shared/shared.wat, int rows folded: wat.py <start of its name>"""
import re,sys
s=open('/Volumes/Worktrees/language-proof/probes/language/cases/shared/shared.wat').read()
def f(n):
    i=s.find('(func $"'+n)
    if i<0: return 'none '+n
    d=0;j=i
    while True:
        c=s[j]
        if c=='(':d+=1
        if c==')':
            d-=1
            if d==0:break
        j+=1
    return s[i:j+1]
row=re.compile(r'local\.set (\d+)\s+local\.set (\d+)\s+local\.get \2\s+local\.get \1\s+i64\.(add|sub).*?else\s+local\.get \d+\s+end',re.S)
for n in sys.argv[1:]:
    t=f(n); t=row.sub(lambda m:'<'+m[3]+'>',t); t=re.sub(r'\n\s+(?!\(|if|else|end|block|loop)',' ; ',t); print(t[:2600]); print()
