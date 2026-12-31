"""Check the status table. Regional replays and optional solver repeats are explicit."""
from audit import *
from collections import Counter
from coverage import old
if __name__=='__main__':
    p=Path('status.csv')
    summary=Counter()
    rows=[]
    solver={}
    from replay import focus,build,digest
    with open('five.csv') as f:
        archive=list(csv.DictReader(f))
    record={(r['case'],int(r['choice'])):r for r in archive}
    assert len(record)==len(archive)==69
    seen=set()
    for r in csv.DictReader(open('repeats.csv')):
        key=r['case'],int(r['choice'])
        assert key not in solver and r['model'] in {'tree','cluster','pruned'}
        assert (r['model']=='cluster')==(r['pct']=='')
        assert int(r['workers']) in (1,4)
        solver[key]=r
    from portable import check_all
    methods=check_all(list(solver.values()),'--write' in sys.argv)
    for name in cases:
        result=classify(name)
        if result==['regional']:
            if '--regional' in sys.argv:
                subprocess.run([sys.executable,'-B','regional.py',name],check=True)
            else:print(name,'requires the separate regional replay')
        for j,kind in enumerate(result):
            if kind=='pending' and (name,j) in solver:
                seen.add((name,j))
                row=solver[name,j]
                result[j]=methods[name,j]
                run='--solver' in sys.argv or ('--five' in sys.argv and name in focus)
                if name in focus or run:M=build(row)
                if name in focus:
                    item=record.pop((name,j))
                    assert item['status']=='INFEASIBLE' and item['model']==row['model']
                    assert int(item['cutoff'])==int(cases[name]['upper'])-1
                    assert (len(M.bounds),len(M.eq),digest(M))==(int(item['variables']),int(item['rows']),item['sha256'])
                if run:
                    from repeat import check
                    status=check(M,1800,int(row['workers']))
                    print(name,j,row['model'],status,flush=True)
                    assert status=='INFEASIBLE',(name,j)
        assert 'pending' not in result,name
        mode='integer'
        summary[mode]+=1
        r=cases[name]
        rows.append([name,r['whole'],r['upper'],len(C[name]),old.get(name,''),mode,' '.join(sorted(set(result)))])
    assert seen==set(methods)==set(solver) and not record
    assert len(rows)==len(C)==len(cases)==140 and sum(map(len,C.values()))==623
    header=['case','whole','splits','choices','old_tree_choices','split_evidence','methods']
    if '--write' in sys.argv:
        with p.open('w') as f:
            writer=csv.writer(f,lineterminator='\n');writer.writerows([header]+rows)
    else:
        assert list(csv.reader(p.open()))==[header]+[list(map(str,r)) for r in rows]
    print(summary)
