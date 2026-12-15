"""Exact rectangle checks. Run with Python 3.10 or later."""
from fractions import Fraction as Q
from functools import lru_cache

@lru_cache(None)
def packed(c,s):
    k=s//c
    t=s-k*c
    d=1-c
    return d**k*(1-t),d**k*(1+k*c*(1-t)/d)

def check(l,h,u,v):
    # C in [l,h], S in [u,v], v=None means infinity
    r=max(Q(35,36)**36,(1-(1-l)/36)**72)
    if v is None:
        D=F=ex=0
    else:
        D,F=packed(h,v)
        ex=(1-v/100)**100
    B=(1/r-1)*(1-F)
    a=2*r-h/2-B*((1-ex)/u-D)
    y=u-h
    b=r*(2-h)-h-max(0,B*(1-l)**2-2*(1-h)*l*(1-1/y))/y
    return min(a,b)

def cover(l,h,u,v,depth=0):
    gap=check(l,h,u,v)
    if gap>0:
        return 1,gap
    assert depth<32,(l,h,u,v,float(gap))
    if v is None or 4*(h-l)>=v-u:
        m=(l+h)/2
        x,y=(l,m,u,v),(m,h,u,v)
    else:
        m=(u+v)/2
        x,y=(l,h,u,m),(l,h,m,v)
    i,a=cover(*x,depth+1)
    j,b=cover(*y,depth+1)
    return i+j,min(a,b)
if __name__=='__main__':
    for rect in [(Q(0),Q(3,5),Q(3),Q(4)),(Q(27,50),Q(3,5),Q(14,5),Q(3)),(Q(0),Q(3,5),Q(4),None)]:
        count,gap=cover(*rect)
        print(rect,count,'boxes, gap exceeds',int(gap*10**8),'/ 10^8')
