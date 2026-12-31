"""Run from regions. Compile wide.cpp or alt.cpp first. No solver needed."""
import csv,json,subprocess,sys
from pathlib import Path
from valid import valid

if not __debug__:raise RuntimeError("Enable assertions")
rows={r["case"]:r for r in csv.DictReader(open("Results.csv"))}
refs=json.load(open("../four/reference.json"))
bounds=json.load(open("../four/bounds.json"))
alt="--alt" in sys.argv
for i,case,T in [(0,"CA_CD",41),(1,"FL_CD",20)]:
    if "--support" in sys.argv:
        if not i:continue
        from integer_test import check
        T=21
    row=rows[case]
    L,U,k,S=[int(row[f]) for f in ("L","U","k","divided")]
    F,W,edges=refs[case[:2]]
    n=len(W)
    assert k*(U-L)<L and n<127 and min(W)>0
    H=[set() for _ in W]
    for a,b in edges:
        H[a].add(b)
        H[b].add(a)
    choices=json.load(open(f"../four/sets/{i}.json"))
    if i==0:assert choices==[[a for a,w in enumerate(W) if w>U]]
    else:assert len(bounds)==len(choices)==226
    for j,B in enumerate(choices):
        if i and bounds[j]>T:continue
        B=set(B)
        assert len(B)==S and all(w<=U or a in B for a,w in enumerate(W))
        base=[max(1,(w-1)//U) if a in B else 0 for a,w in enumerate(W)]
        high=S+sum(w for a,w in enumerate(W) if a not in B)//L
        for r in range(k-T,high+1):
            data=f"{L} {U} {n} {k} {r}"+(f" {T}" if alt else "")+"\n"
            for a,neighbors in enumerate(H):
                if "--support" in sys.argv:
                    neighbors={b for b in neighbors if a in B or b in B or W[a]+W[b]<=U}
                adj=([len(neighbors)]+sorted(neighbors) if alt else [sum(1<<b for b in neighbors)])
                data+=" ".join(map(str,[W[a],base[a],*adj]))+"\n"
            cmd=["./alt"] if alt else ["./wide",str(T-k+r)]
            out=subprocess.run(cmd,text=True,capture_output=True,input=data,check=True)
            candidates=out.stdout.splitlines()
            assert int(out.stderr.split()[-1])==len(candidates)
            if "--support" in sys.argv:
                assert not alt
                for line in candidates:assert not check(j,line,T)
            elif alt:
                for line in candidates:
                    groups=[set(map(int,x[:-1].split(","))) for x in line.split()]
                    assert len(groups)==r
                    assert not all(valid(v,B,U,W,H) for v in groups)
            else:assert not candidates
            print(case,j,T,r,len(candidates),0,flush=True)
