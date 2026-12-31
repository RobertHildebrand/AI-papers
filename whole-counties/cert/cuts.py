"""Additional capacity inequalities for connected sets of fragment roots."""
from linear import *
def strengthen(M,limit=3):
    G,w,L,U,A,d,n,parents,whole,edges=M.data
    H={a:set() for a in A}
    for i,j in edges:H[i].add(j);H[j].add(i)
    def visit(S,F,ban):
        yield S
        if len(S)>=limit:return
        while F:
            i=F.pop();ban.add(i)
            yield from visit(S|{i},(F|H[i])-ban,ban.copy())
    for root in A:
        for S in visit({root},{a for a in H[root] if a>root},{a for a in A if a<=root}):
            v=sum(w[i] for i in S)
            out=[edges[i,j] for i in S for j in H[i]-S]
            inc=[edges[j,i] for i in S for j in H[i]-S]
            x=[n[i] for i in S]
            terms=[(p,z) for i in S for p,z in whole[i] if p]
            # v + sum pz <= U n + floor(U/2) out ; >= L n - floor(U/2) in
            # for upper bound use rounding modulo U, treating outward edges as negative mass
            # integer y >= (v + sum pz)/u => r y >= r ceil(v/u) + sum (r floor(p/u)+max(0,p%u+r-u)) z
            for sign,u,side in [(1,U,out),(-1,L,inc)]:
                r=(sign*v)%u
                if not r:continue
                def coef(p):return r*(p//u)+max(0,p%u+r-u)
                c=coef(-(U//2))
                vals=[(coef(sign*p),z) for p,z in terms if coef(sign*p)]
                M.add(-r*((sign*v)//u+1),(-sign*r,x),(c,side),*vals)
            # Round at half-unit scale for the upper bound
            r=(2*v)%U
            if r:
                M.add(-r*(2*v//U+1),(-2*r,x),(-r,out),*((r*(2*p//U)+max(0,2*p%U+r-U),z) for p,z in terms))
    return M
