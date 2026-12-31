"""Regenerate a standalone record of independent infeasibility checks."""
import csv,hashlib,json,sys
from concurrent.futures import ProcessPoolExecutor,as_completed
from linear import C,tree,instance
from clusters import cluster
focus={'CA_SS','IL_SH','MO_SH','NC_SH','NC_CD'}
def build(r):
    name,j=r['case'],int(r['choice'])
    if r['model']=='cluster':return cluster(name,C[name][j])
    assert r['model'] in ('tree','pruned')
    return tree(name,C[name][j],int(r['pct']),pruned=r['model']=='pruned')
def digest(M):
    raw=json.dumps([M.bounds,M.eq],sort_keys=True,separators=(',',':')).encode()
    return hashlib.sha256(raw).hexdigest()
def run(r):
    from repeat import check
    M=build(r)
    status=check(M,1800,int(r['workers']))
    assert status=='INFEASIBLE',(r,status)
    return [r['case'],int(r['choice']),instance(r['case'])[-1]-1,r['model'],len(M.bounds),len(M.eq),digest(M),status]
if __name__=='__main__':
    records=[]
    with ProcessPoolExecutor(int(sys.argv[1])) as pool:
        jobs=[r for r in csv.DictReader(open('repeats.csv')) if r['case'] in focus or '--all' in sys.argv]
        jobs.sort(key=lambda r:(r['model']=='tree',r['case']!='MO_SH',-int(r['choice'])))
        futures=[pool.submit(run,r) for r in jobs]
        for task in as_completed(futures):
            row=task.result()
            records.append(row)
            print(*row[:6],row[-1],file=sys.stderr,flush=True)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['case','choice','cutoff','model','variables','rows','sha256','status'])
    out.writerows(sorted(records))
