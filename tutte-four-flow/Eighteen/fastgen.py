from audit_split import *
import subprocess

s = subprocess.Popen(
    ["./fast"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
)
out = {}
for key, g in instances():
    G = simplify(g)
    print(len(G), *(a for e in G for a in e), file=s.stdin, flush=True)
    w = json.loads(s.stdout.readline())
    if w is None:
        print("missing", key, flush=True)
        continue
    out[key] = w
    if len(out) % 100 == 0:
        print(len(out), flush=True)
json.dump(out, open("minors.json", "w"))
