"""Bounds on c(n,k). Run python3 bounds.py 3 7. Exact parity enumeration for k<=9."""
from math import comb, factorial, isqrt
from parity import excess
from pathlib import Path
from energy_bounds import bounds as energy_bounds

quartets = {(n,k):new for n,k,old,new in
            (map(int,line.split()) for line in
             Path(__file__).with_name("verified-quartets.txt").read_text().splitlines())}

def bounds(n,k):
    if n<1 or k<0: raise ValueError('require n>=1 and k>=0')
    N=2**n
    if n==1: return 2,2
    if k<=4:
        z=[N,2*N-2,2*N-2,2*N-2,2*N][k]
        return z,z
    if n==2 and k<=9:
        v=[7,8,9,8,8][k-5]
        return v,v
    if k<=n+1 or (8<=k<=12 and n==k-2):
        v=2*N-k+comb(k,3)
        return v,v
    B=comb(k,3)
    a,b=2,k+1
    while b-a>1:
        t=(a+b)//2
        if N*comb(t,3)<=B: a=t
        else: b=t
    upper=min(N*a+(B-N*comb(a,3))//comb(a,2)-k,
              N+((k+1)//2)*(N-2),(2*(k+1)+2)//3*(N-2)+2)
    if k<=9: upper=min(upper,2*N+excess(n,k)-k)
    upper=min(upper,quartets.get((n,k),upper),energy_bounds(n,k)[1])
    lo=2*N-2
    # A witness in dimension d with j nonvertices and v vertices.
    W=[(3,5,18),(3,6,20),(4,6,40)]
    W.extend((2,j,v) for j,v in enumerate([4,6,6,6,8,7,8,9,8,8]))
    for d,j,v in W:
        if d<=n and (j<<(n-d))<=k:
            lo=max(lo,((v+j)<<(n-d))-k)
    # For fixed cube dimension use the largest feasible alternating witness.
    for s in range(min(n-2,k.bit_length()-1)+1):
        j=min(k>>s,n-s+1)
        if j>=3:
            lo=max(lo,2*N+(comb(j,3)<<s)-k)
        j=n-s+2
        if 8<=j<=12 and (j<<s)<=k:
            lo=max(lo,2*N+(comb(j,3)<<s)-k)
    # Published volume bounds, using integer roots.
    def root(x,r):
        a,b=0,1<<((x.bit_length()+r-1)//r)
        while b-a>1:
            m=(a+b)//2
            if m**r<=x: a=m
            else: b=m
        return a
    lo=max(lo,root(k//(2*n),n+1)**(n-1))
    # Quadratic columns, Theorem 6. Two binary searches for the grid scale.
    d=n-1
    def base(t): return t**d*d*(t-1)*(t-2)//6
    for margin in (0,1):
        a,b=1,3+root(6*k//d,d+2)
        while b-a>1:
            t=(a+b)//2
            if base(t)+margin*t**(d+1)<=k: a=t
            else: b=t
        if a<2: continue
        t=a
        M=t**d
        rem=(k-base(t))%M
        lo=max(lo,2*M-rem)
        if rem:
            deficit=M-rem
            goal=(deficit*t+M-1)//M
            h=(isqrt(1+8*goal)-1)//2
            if h*(h+1)//2<goal: h+=1
            if h<=min(t,1+(k-base(t))//M):
                lo=max(lo,2*M+deficit-(M//t)*(h*(h+1)//2))
    if n==2: upper=min(upper,root(443**3*(k+4)//100**3,3))
    if k.bit_length()>n:
        upper=min(upper,root((65536*n**4)**(n+1)*(factorial(n)*k)**(n-1),n+1))
    if lo>upper: raise ArithmeticError('inconsistent bounds')
    return lo,upper
if __name__=='__main__':
    import sys
    n,k=map(int,sys.argv[1:])
    l,u=bounds(n,k)
    print(f'c({n},{k}) = {l}' if l==u else f'{l} <= c({n},{k}) <= {u}')
