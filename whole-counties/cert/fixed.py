"""Fix the contact counts. Charge all minimum contributions before making columns."""
from linear import *
from forced import test
def model(name,B,extra):
    G,w,k,L,U,b,E=instance(name)
    D=set(B)
    d={i:max(2,(w[i]+U-1)//U) for i in D}
    for i in extra:d[i]+=1
    r=[max(0,x-(d.get(i,1)-1)*U) for i,x in enumerate(w)]
    ticks=0
    def grow(S,F,ban,p):
        nonlocal ticks
        ticks+=1
        if ticks>70000:raise OverflowError
        if p>=L or S&D:yield tuple(sorted(S)),p
        while F:
            j=F.pop();ban.add(j)
            if p+r[j]<=U:yield from grow(S|{j},(F|G[j])-ban,ban.copy(),p+r[j])
    columns=[]
    for i in range(len(w)):
        columns.extend(grow({i},{j for j in G[i] if j>i},set(range(i+1)),r[i]))
    M=Model();hits=defaultdict(list);sup=defaultdict(list);x=[]
    bundles=defaultdict(list)
    for S,p in sorted(columns):
        j=M.var(0,min(d.get(i,1) for i in S));x.append(j)
        for i in S:hits[i].append(j)
        if D.intersection(S):bundles[tuple(sorted(D.intersection(S)))].append((j,p))
    for i in range(len(w)):M.equal(d.get(i,1),(1,hits[i]))
    M.equal(k,(1,x))
    for A,terms in sorted(bundles.items()):
        y=[]
        for i in A:
            t=M.var(0,w[i]-r[i]*d[i]);y.append(t);sup[i].append(t)
        M.add(0,(1,y),*((p-U,[j]) for j,p in terms))
        M.add(0,(-1,y),*((max(0,L-p),[j]) for j,p in terms))
    for i in sorted(D):M.equal(w[i]-r[i]*d[i],(1,sup[i]))
    M.order=[x]
    return M

def patterns(name,B):
    G,w,k,L,U,b,E=instance(name)
    D=set(B);m={i:max(2,(w[i]+U-1)//U) for i in D}
    for q in range(E+b-sum(m.values())):
        for extra in itertools.combinations_with_replacement(B,q):
            d=m.copy()
            for i in extra:d[i]+=1
            try:
                if test(G,w,k,L,U,D,d,5000):continue
            except OverflowError:pass
            yield extra

def prove_all(name,j,B):
    # Enumeration is exponential in the number of excess contacts.
    from derive import derive
    output=[]
    for extra in patterns(name,B):
        M=model(name,B,extra)
        t=derive(M,5)
        output.append(t)
    return output
if __name__=='__main__':
    import lzma
    Path('fixed').mkdir(exist_ok=True)
    for name in sys.argv[1:]:
        for j,B in enumerate(C[name]):
            try:
                t=prove_all(name,j,B)
                p=Path(f'fixed/{name}-{j}.xz')
                p.write_bytes(lzma.compress(json.dumps(t,separators=(',',':')).encode(),preset=1))
                print(name,j,len(t),p.stat().st_size,flush=True)
            except (OverflowError,TimeoutError,ValueError,AssertionError,RecursionError) as ex:
                print(name,j,type(ex).__name__,flush=True)
                break
