"""Check the grid and summarize Gurobi results. --partial permits missing runs."""
import csv,math,sys
from fractions import Fraction as F
from statistics import median
partial='--partial' in sys.argv
def rows(path):
    with open(path+'.csv') as f:return list(csv.DictReader(f))
grid=rows('grid')
keys=['U','m','p','t']
assert len(grid)==len({tuple(r[k] for k in keys) for r in grid})==90
def match(r):
    i=int(r['id'])
    assert all(r[k]==grid[i][k] for k in keys)
    return i,F(grid[i]['optimum'])
algo={}
for r in rows('study_exact'):
    i,opt=match(r)
    assert i not in algo and F(r['makespan'])==opt
    algo[i]=float(r['joint_us'])
    assert median(float(r['batch'+str(j)]) for j in range(7))==algo[i]
runs={}
for r in rows('gurobi'):
    i,opt=match(r)
    name=r['model']
    assert name in ('S','A','B','C') and (i,name) not in runs
    D=int(r['D'])
    assert D==math.lcm(F(r['t']).denominator,F(r['p']).denominator)
    val=opt*D
    assert val.denominator==1
    ub,lb,sim,hit,sec=[float(r[k]) for k in ['incumbent_tick','bound_tick','replay_tick','gap_sec','sec']]
    assert lb<=val+0.01 and val<=ub+0.01,(r,val)
    assert (ub>=1e90 and sim<0) or (val<=sim<=ub+.01),(r,val)
    assert r['status'] in ('2','9') and 0<sec
    assert hit<=sec+.001 and (hit<0 or ub<1e90)
    assert hit>=0 or ub>=1e90 or abs(ub-lb)>.001*ub
    proof=r['status']=='2'
    if proof: assert hit>=0 and abs(ub-val)<.01 and abs(lb-val)<.01 and sim==val,(r,val)
    runs[i,name]=dict(hit=hit,proof=proof,inc=ub<1e90,match=abs(ub-val)<.01,sim=sim==val,
                      sec=sec,build=float(r['build']),nodes=float(r['nodes']))
assert partial or (len(runs)==360 and len(algo)==90)
def med(xs):return round(median(xs),5) if xs else '-'
print(len(runs),'models,',len(algo),'specialized calls')
print('lot model n feasible match replay gap proof med_gap_s med_proof_s paired_ratio max_s med_build_s')
for u in [100,1000,None]:
    ids=[i for i,r in enumerate(grid) if not u or int(r['U'])==u]
    for k in 'SABC':
        pairs=[(i,runs[i,k]) for i in ids if (i,k) in runs]
        rr=[r for i,r in pairs]
        if not rr:continue
        print(u,k,len(rr),sum(r['inc'] for r in rr),sum(r['match'] for r in rr),
              sum(r['sim'] for r in rr),sum(r['hit']>=0 for r in rr),sum(r['proof'] for r in rr),
              med([r['hit'] for r in rr if r['hit']>=0]),med([r['sec'] for r in rr if r['proof']]),
              med([r['sec']*1e6/algo[i] for i,r in pairs if r['proof'] and i in algo]),
              round(max(r['sec'] for r in rr),3),med([r['build'] for r in rr]))
    times=[algo[i] for i in ids if i in algo]
    if times:print('Algorithm 2 median and maximum us',med(times),max(times))
    for key in ['proof','match']:
        print(key,'union',sum(any(runs[i,k][key] for k in 'SABC' if (i,k) in runs) for i in ids))
if not partial:
    for k in 'SABC':
        print(k,'proofs by 1, 5, 10 s',*[sum(runs[i,k]['proof'] and runs[i,k]['sec']<=s for i in range(90)) for s in (1,5,10)])
        print(k,'no nodes large',sum(runs[i,k]['nodes']==0 for i in range(45,90)))
if '--tex' in sys.argv and not partial:
    names={'S':'SSC','A':'A','B':'B$^+$','C':'C'}
    def fmt(seq):
        return f'{median(seq):.3f}' if seq else '---'
    with open('gurobi_table.tex','w') as f:
        for offset in [0,45]:
            if offset:f.write('\\midrule\n')
            for k in 'SABC':
                sample=[runs[i,k] for i in range(offset,offset+45)]
                times=[r['sec'] for r in sample if r['proof']]
                hits=[r['hit'] for r in sample if r['hit']>=0]
                cells=[grid[offset]['U'],names[k],sum(r['inc'] for r in sample),
                       sum(r['match'] for r in sample),len(hits),fmt(hits),len(times),fmt(times)]
                f.write(' & '.join(map(str,cells))+r'\\'+'\n')
if not partial:
    for size in [100,1000,None]:
        ids=[i for i,r in enumerate(grid) if size is None or int(r['U'])==size]
        solved={i:[runs[i,k]['sec'] for k in 'SABC' if runs[i,k]['proof']] for i in ids}
        best={i:min(tt) for i,tt in solved.items() if tt}
        ratios=[t*1e6/algo[i] for i,t in best.items()]
        print('lot, solved by any, median fastest successful seconds, median paired factor, minimum factor',
              size,len(best),med(list(best.values())),med(ratios),min(ratios,default=None))
    print('No incumbent',sum(not r['inc'] for r in runs.values()),'Total optimal',sum(r['proof'] for r in runs.values()),
          'Total hits',sum(r['hit']>=0 for r in runs.values()),'max seconds',max(r['sec'] for r in runs.values()))
