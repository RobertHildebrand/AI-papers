"""Run from cert, after primary.py. No numerical checks or historic bounds required."""
from primary import audit
from rows import *
import subprocess
import tempfile
assert sys.flags.optimize==0
for case in ('FL_CD','KS_SH'):
    assert audit(case)==C[case]
    assert ref[case[:2]]==json.load(open('../four/reference.json'))[case[:2]]
source=Path('../regions')
for case,cmd,filename in [('KS_SH',['kansas_exact.py','--both'],'../regions/kansas_counts.txt'),
                          ('FL_CD',['panhandle.py','--cert'],'florida_all.txt')]:
    if len(sys.argv)>1 and case not in sys.argv[1:]:continue
    result=subprocess.run([sys.executable,'-B',*cmd],cwd=source,text=True,stdout=subprocess.PIPE,check=True)
    assert result.stdout.splitlines()==Path(filename).read_text().splitlines()
    print(case,'matched',len(result.stdout.splitlines()),flush=True)
