"""Check the status table. Regional replays and optional solver repeats are explicit."""
from audit import *
from collections import Counter
from coverage import old
p=Path('status.csv')
summary=Counter()
rows=[]
solver={(r['case'],int(r['choice'])):int(r['pct']) for r in csv.DictReader(open('repeats.csv'))}
for name in cases:
    result=classify(name)
    if result==['regional']:
        if '--regional' in sys.argv:
            subprocess.run([sys.executable,'-B','regional.py',name],check=True)
        else:print(name,'requires the separate regional replay')
    for j,kind in enumerate(result):
        if kind=='pending' and (name,j) in solver:
            result[j]='CP-SAT'
            if '--solver' in sys.argv:
                from repeat import check
                M=tree(name,C[name][j],solver[name,j])
                assert check(M,600)=='INFEASIBLE',(name,j)
    mode='prior' if 'pending' in result else 'solver' if 'CP-SAT' in result else 'integer'
    summary[mode]+=1
    r=cases[name]
    rows.append([name,r['whole'],r['upper'],len(C[name]),old.get(name,''),mode,' '.join(sorted(set(result)))])
assert len(rows)==len(C)==len(cases)==140 and sum(map(len,C.values()))==623
header=['case','whole','splits','choices','old_tree_choices','split_evidence','methods']
if '--write' in sys.argv:
    with p.open('w') as f:
        writer=csv.writer(f,lineterminator='\n');writer.writerows([header]+rows)
else:
    assert list(csv.reader(p.open()))==[header]+[list(map(str,r)) for r in rows]
print(summary)
