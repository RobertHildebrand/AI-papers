import pair,time,networkx,json
from pathlib import Path
Path("results").mkdir(exist_ok=True)
x=[0,1,0,1,0,1]
meta=dict(case='test',rng_seed=47291,start=0,k=2,L=2,U=4,seed_hash=pair.digest(x),limit=.36)
def fake(G,c,p,q,g,x,k,L,U,budget,report,t,seed,restart):
 j=[pair.permutation(3,0,i)[0:3] for i in range(3)].index(c[::2])
 assert restart==(j>0) and seed==pair.search_seed(47291,0,j)
 if j!=1:assert pair.repair.intensive==(j==2)
 if j==0:report('first',1,3,[0,0,1,0,0,1])
 if j==2 and finish:report('last',3,3,[0,0,1,1,1,1])
 time.sleep(1)
pair.improved.run=fake
pair.classic.run=lambda *a:fake(*a,True)
for finish in [False,True]:
 pair.trial(meta,networkx.complete_graph(6),[0,0,1,1,2,2],[1]*6,[],[],x,3,0,[str(i//2) for i in range(6)])
 d=json.loads(Path('results/test-s47291-g0.json').read_text())
 assert len(d['attempts'])==3 and d['status']==('proved' if finish else 'limit')
