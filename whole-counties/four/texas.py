"""Integer lower bound under the Texas House whole-county optimum."""
import json,csv
from pathlib import Path
root=Path(__file__).parent
r=next(r for r in csv.DictReader((root/'Results.csv').open()) if r['case']=='TX_SH')
F,p,E=json.loads((root/'reference.json').read_text())['TX']
U=int(r['U'])
oversized={i for i,q in enumerate(p) if q>U}
assert len(oversized)==int(r['divided'])==24
a,b=F.index('48257'),F.index('48113')
N={j for e in E if a in e for j in e if j!=a}
assert a not in oversized and N&oversized=={b}
assert p[a]<int(r['L']) and min(p[a]+p[i] for i in N-{b})==204851>U
def contacts(n):return (n+U-1)//U
base=sum(contacts(p[i])-1 for i in oversized)
assert base==99 and contacts(p[b])==13 and contacts(p[b]+p[a])==14
print('Texas House lower bound',base+1)
