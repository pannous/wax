import re,sys
text=open(sys.argv[1]).read(); wat=open(sys.argv[2]).read() if sys.argv[2].endswith('txt') else ''
for part in sys.argv[3 if wat else 2:]:
    for m in re.finditer(r'⟨"([^"]*)", \[', text):
        if m.group(1).startswith(part):
            end=text.find('\n',m.start()); nxt=text.find('⟩, ⟨"',m.start()); stop=min(x for x in (end,nxt) if x>0) if max(end,nxt)>0 else len(text)
            print('F', text[m.start():stop][:900]); break
    else: print('no form', part)
    if wat:
        i=wat.find('(func $'+part) 
        if i<0: i=wat.find('(func $"'+part)
        print('W', wat[i:i+1100] if i>=0 else 'none')
