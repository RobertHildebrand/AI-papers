"""Re-solve all improved support bounds on county data, without using plan labels."""
import guarded as d
from pathlib import Path
import csv,json,random,sys
d.rng=random.Random(116)
data=Path('../data')
records=json.loads((data/'Followup.json').read_text())
for a in csv.DictReader((data/'Followup.csv').open()):
 case=a['case']
 if sys.argv[1:] and case not in sys.argv[1:]:continue
 if a['bound']=='initial':continue
 d.setup(next(r for r in d.rows if r['case']==case))
 goal=int(a['lower'])
 calls=records[case][a['bound']]['proof']
 if any(c[0]=='cluster' and c[2]>=goal for c in calls):
  from bound import dual
  bound,status,dt=dual(d.H,d.W,d.K,d.L,d.U,d.S,int(a['upper']),900)
  assert bound>=goal,(case,bound,status)
  print('Confirmed by cluster bound',case,bound)
  continue
 M=d.Master(d.H,list(d.H),d.W,d.K,d.L,d.U)
 M.entry=dict.fromkeys(M.entry,0)
 n=0
 for E in d.combinations(sorted(set(d.H)-d.D),d.S-len(d.D)):
  B=d.D|set(E)
  if M.conditional(B,50000)[0]=='reject':continue
  n+=1
  cutoffs=sorted({t for group,t,b in calls if group==sorted(B) and b>=goal})
  assert cutoffs,(case,B)
  for t in cutoffs:
   R=d.gen(d.H,d.W,B,d.L,d.U,t,100000)
   lb,_=d.model(B,R,t,600,True,goal-1)
   if lb>=goal:break
  else:raise RuntimeError((case,B,'bound not reproduced within budget'))
 assert n
 print('Confirmed by supports',case,n,goal)
