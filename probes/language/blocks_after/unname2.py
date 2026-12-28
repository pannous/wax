import json
t='/Users/me/.claude/projects/-Volumes-Worktrees-language-proof/cb2e9cd1-d70a-43cc-81d7-f34bef2dfddf.jsonl'
found=None
for l in open(t):
    if 'unname.py && python3' in l:
        for c in json.loads(l).get('message',{}).get('content',[]):
            if isinstance(c,dict) and c.get('type')=='tool_use' and 'unname.py && python3 - ' in c['input'].get('command',''): found=c['input']['command']
b=found.split("python3 - <<'E'\n",1)[1].split("\nE\n",1)[0]
open('../unname2.py','w').write(b+"\n")
