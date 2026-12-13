"""Standalone verification using outward rounded intervals. Run python3 extended.py."""
from fractions import Fraction
from math import isqrt
if not __debug__: raise RuntimeError("Please enable assertions")
S=10**40
class I:
    def __init__(self,a,b=None):
        if b is None:
            z=Fraction(a)*S
            a,b=z//1,-(-z//1)
        assert type(a)==type(b)==int and a<=b
        self.a,self.b=a,b
    def __neg__(x): return I(-x.b,-x.a)
    def __add__(x,y):
        y=iv(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __sub__(x,y): return x+-iv(y)
    def __rsub__(x,y): return iv(y)+-x
    def __mul__(x,y):
        y=iv(y)
        p=[a*b for a in (x.a,x.b) for b in (y.a,y.b)]
        return I(min(p)//S,-(-max(p)//S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y)
        assert y.a*y.b>0
        return x*I(S*S//y.b,-((-S*S)//y.a))
    def sqrt(x):
        return I(isqrt(x.a*S),isqrt(x.b*S)+1)
    def mag(x): return max(abs(x.a),abs(x.b))
def iv(x): return x if isinstance(x,I) else I(x)
def vec(s): return list(map(I,s.split()))
def add(u,v): return [a+b for a,b in zip(u,v,strict=True)]
def sub(u,v): return add(u,scale(-1,v))
def scale(k,u): return [k*a for a in u]
def dot(u,v): return sum(a*b for a,b in zip(u,v,strict=True))
def cross(u,v): return [u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3)]
def norm(v): return dot(v,v).sqrt()
def solve(cols,w):
    rows=[list(r)+[b] for r,b in zip(zip(*cols),w,strict=True)]
    for j in range(6):
        k=max(range(j,6),key=lambda k:rows[k][j].mag())
        rows[k],rows[j]=rows[j],rows[k]
        rows[j]=[z/rows[j][j] for z in rows[j]]
        for i in range(6):
            if i!=j: rows[i]=sub(rows[i],scale(rows[i][j],rows[j]))
    return [r[-1] for r in rows]
B=[vec(x+' .016637') for x in ['.150037 -.040202','.150037 .040202','-.040202 .150037','-.109834 .109834','-.109834 -.109834','-.040202 -.150037']]
T=[vec(x+' -.016637') for x in ['.109834 -.109834','.109834 .109834','.040202 .150037','-.150037 .040202','-.150037 -.040202','.040202 -.150037']]
def odd(v):
    x,y,z=v
    c=I(3).sqrt()
    return [(c*x-y)/2,(x+c*y)/2,z]
def check(p,q,m,cap):
    # Unit quaternion proportional to (1,q), with scalar component first.
    def rotate(v,r=q):
        return add(v,scale(I(2)/(1+dot(r,r)),cross(r,add(v,cross(r,v)))))
    for i in range(3):
        assert rotate([I(int(k==i)) for k in range(3)])[i].a>S//2
    top=vec('0 0 .65')
    h=scale(I('14.47'),p)
    cols=[[],[]]
    for i in range(2):
        for b,t in zip(B,T):
            if i: b,t=odd(b),odd(t)
            rest=add(sub(t,b),vec('0 0 .5069351'))
            a=add(p,rotate(b)) if i else b
            z=add(top,t) if i else add(p,rotate(t))
            leg=sub(z,a)
            d=norm(leg)
            assert d.a>I('.38044').b and d.b<I('.580434').a
            u=scale(I(1)/d,leg)
            # .574 > cos(55 degrees). Both joint inequalities.
            for r in (rest,rotate(rest)):
                assert (dot(r,u)-I('.574')*norm(r)).a>0
            assert dot(u,rotate(vec('0 0 1')) if i else vec('0 0 1')).a>0
            cols[i].append(cross(a,u)+u)
            if i:
                h=add(h,scale(I('.2'),add(a,scale(I('.089'),u))))
                h=add(h,scale(I('.15'),sub(z,scale(I('.05'),u))))
    g=vec('0 0 -9.81')
    F=scale(I('7.235')+m,g)
    f0=solve(cols[0],cross(h,g)+add(F,scale(I('16.57'),g)))
    f1=solve(cols[1],cross(top,F)+F)
    inv=lambda v:rotate(v,scale(-1,q))
    printed=solve(cols[1],inv(cross(sub(top,p),F))+inv(F))
    assert max(z.mag() for z in f0+f1+printed)<I(cap).a
    print('kg',m,'peak bounds in N (bottom, upper global, upper M17)',
          [(max(z.mag() for z in f)*100000+S-1)//S/100000 for f in [f0,f1,printed]])
for p,q,M,t in [
 ('0.2654258296480 -0.1216438283702 0.3368308201797','0.0014651745057 -0.0191400805985 0.0311919147565',0,'348.76084'),
 ('0.2660500106949 -0.1226588044173 0.3351026721334','0.0000114585453 -0.0035430444695 0.0057661734077',5,'417.228'),
 ('0.2630908734975 -0.1289716408103 0.3352825058715','0.0000490660666 0.0059408452255 -0.0097007842579',10,'485.10546')]:
    for m in sorted({0,M}):check(vec(p),vec(q),m,t)
check(vec('0.2651114261484 -0.1247471657091 0.3351546638686'),vec('-0.0000003180613 -0.0003549698738 0.0005782986139'),7,'443.82974')
for m,t in [(0,"358.62679"),(5,"419.207"),(10,"494.97141")]:
    check(vec('0.2651557829849 -0.1245854510241 0.3352232800941'),vec('0.0000028318248 -0.0011857315009 0.0019314521236'),m,t)
