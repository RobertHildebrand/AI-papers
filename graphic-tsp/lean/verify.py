"""Run with lake env python3 verify.py after obtaining the pinned Mathlib build."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os, re, subprocess, sys
os.chdir(Path(__file__).resolve().parent)
if not __debug__:
    raise RuntimeError('Use Python with assertions enabled')
def check_sources():
    manifest=[line.split('\t') for line in Path('manifest.tsv').read_text().splitlines()[1:]]
    paths = {p.as_posix() for p in Path('TSP').rglob('*.lean')} | {p.as_posix() for p in Path('.').glob('*.lean')}
    assert len(paths)==len(manifest) and paths=={n for n,_,_ in manifest}
    for name,_,digest in manifest:
        if sha256(Path(name).read_bytes()).hexdigest()!=digest:
            raise ValueError('Source digest mismatch for '+name)
    deps={}
    def visit(module):
        if module in deps:
            return
        text=Path(module+'.lean').read_text()
        reqs=[s.replace('.','/') for s in re.findall(r'^import ([\w.]+)',text,re.M)
              if s.split('.')[0] not in ('Lean','Mathlib','Std','Init')]
        deps[module]=reqs
        for r in reqs:
            visit(r)
    visit('AuditImprovement')
    assert {s+'.lean' for s in deps}|{'ReplayImprovement.lean'}==paths
    list(TopologicalSorter(deps).static_order())
    print('Source hashes and dependency coverage verified.',len(deps),'modules plus replay.',flush=True)
    return deps

def run():
    deps=check_sources()
    subprocess.run([sys.executable,'check_constants.py'],check=True)
    subprocess.run(['lean','--version'],check=True)
    jobs=int(os.environ.get('RANK_JOBS','4'))
    with TemporaryDirectory(prefix='tsp-check-') as td:
        env=os.environ.copy()
        env['LEAN_PATH']=td+os.pathsep+env.get('LEAN_PATH','')
        def build(n):
            out=Path(td)/(n+'.olean')
            out.parent.mkdir(parents=True,exist_ok=True)
            run=subprocess.run(['lean','-j2','-o',str(out),n+'.lean'],env=env,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if run.returncode or 'sorryAx' in run.stdout or "declaration uses 'sorry'" in run.stdout:
                print(run.stdout,flush=True)
                raise RuntimeError(n)
            if n=='AuditImprovement':
                print(run.stdout,flush=True)
                if 'AUDIT PASSED' not in run.stdout:
                    raise RuntimeError('Missing audit result')
            return n
        scheduler=TopologicalSorter(deps)
        scheduler.prepare()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            running=set()
            while scheduler.is_active():
                running.update(pool.submit(build,n) for n in scheduler.get_ready())
                f=next(as_completed(running))
                running.remove(f)
                n=f.result()
                scheduler.done(n)
                print('Checked',n,flush=True)
        res=subprocess.run(['lean','--run','ReplayImprovement.lean'],env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(res.stdout,flush=True)
        if res.returncode or 'REPLAY PASSED' not in res.stdout:
            raise RuntimeError('Kernel replay failed')
    print('PASS. Unrestricted and weighted results checked.')
if __name__=='__main__':
    run()
