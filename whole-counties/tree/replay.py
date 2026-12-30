"""Replay the minimum bound across all eligible divided sets; no block file needed."""
import prepare,flow,tight,pool,sys,json,csv
from pathlib import Path
assert __debug__
data=Path('../data')
spec=json.load(open(data/'Tree.json'))
for i,row in enumerate(csv.DictReader(open(data/'Tree.csv'))):
 name=row['case']
 if sys.argv[1:] and name not in sys.argv[1:]:continue
 target=int(row['lower'])
 if target<=int(row['old_lb']):continue
 if row['bound']=='integer':
  import integer
  continue
 sets=json.load(open(f'sets/{i}.json'))
 assert prepare.rows[i]['case']==name and len(sets)==len(spec[name])
 # Recompute screening, including all optional split choices.
 assert sorted(prepare.sets(i))==sorted(sets)
 for j,(A,(val,src)) in enumerate(zip(sets,spec[name])):
  assert val>=target
  if src.startswith('pool'):
   b,_=pool.pool(i,j,int(src.split()[1]),900)
  else:
   engine=tight if src=='tight' else flow
   engine.setup(engine.rows[i])
   B=set(A)
   R=engine.gen(engine.H,engine.W,B,engine.L,engine.U,1,200000)
   b,_=engine.flow(B,R,target-1,900)
  if b<target:raise RuntimeError((name,j,b,'replay inconclusive'))
 print('Reproduced',name,target,len(sets))
