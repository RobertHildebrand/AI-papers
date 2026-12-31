"""Export the independent exclusion models in CPLEX LP format."""
from replay import *
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED

def lp(M):
    lines=['Minimize',' obj: 0 x0','Subject To']
    for j,(rhs,row) in enumerate(M.eq):
        line=f' r{j}:'
        for i,c in sorted(row.items()):
            if not c:continue
            if len(line)>190:
                lines.append(line);line=' '
            line+=' {} {} x{}'.format('+' if c>0 else '-',abs(c),i)
        if not any(row.values()):line+=' 0 x0'
        lines.append(line+f' <= {rhs}')
    lines.append('Bounds')
    for i,(a,b) in enumerate(M.bounds):lines.append(f' {a} <= x{i} <= {b}')
    lines.append('Generals')
    lines.extend(f' x{i}' for i in range(len(M.bounds)))
    return '\n'.join(lines+['End',''])

def test(raw,M):
    import tempfile,gurobipy as gp
    with tempfile.NamedTemporaryFile(suffix='.lp') as file:
        file.write(raw);file.flush()
        with gp.read(file.name) as m:
            assert (m.NumVars,m.NumConstrs)==(len(M.bounds),len(M.eq))
            for x in m.getVars():
                assert x.VType in ('I','B') and (x.LB,x.UB)==M.bounds[int(x.VarName[1:])] and x.Obj==0
            for c in m.getConstrs():
                rhs,row=M.eq[int(c.ConstrName[1:])]
                assert c.Sense=='<' and c.RHS==rhs
                a=m.getRow(c)
                assert {int(a.getVar(i).VarName[1:]):a.getCoeff(i) for i in range(a.size())}=={i:u for i,u in row.items() if u}

if __name__=='__main__':
    with ZipFile(sys.argv[1],'w') as archive:
        for r in csv.DictReader(open('repeats.csv')):
            if r['case'] not in focus and '--all' not in sys.argv:continue
            M=build(r)
            raw=lp(M).encode('ascii')
            if '--test' in sys.argv:test(raw,M)
            archive.writestr(ZipInfo(f"{r['case']}-{r['choice']}.lp"),raw,compress_type=ZIP_DEFLATED)
