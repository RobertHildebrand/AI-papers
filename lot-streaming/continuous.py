from fractions import Fraction as F
from itertools import product
def real(U,m,p,t,N):
    a=[F(1)]
    P=[F(0)]
    y=[None]
    Q=F(0)
    for j in range(1,N+1):
        a.append(sum(a[-m:])/p)
        P.append(P[-1]+a[-1])
        Q+=P[-2]
        y.append((U-t*Q)/P[-1])
    k=max(j for j in range(1,N+1) if y[j]>=0)
    free=[F(0)]*m; time=F(0)
    for j in range(k,0,-1):
        size=a[j]*y[k]+t*P[j-1]
        time+=t+size
        b=(j-1)%m
        assert free[b]<=time
        free[b]=time+p*size
    assert max(free)==U+k*t+y[k]
    return k,max(free),y
if __name__=='__main__':
    for t,m,p in product(map(F,['1/5',1,5]),[2,5],map(F,['1/5',1,5])):
        k,M,y=real(1000,m,p,t,500)
        print(t,m,p,k,round(float(M),6))
        if m==5 and t==F(1,5) and p==5:print('138:',float(1000+t*138+y[138]))
        if m==5 and t==F(1,5) and p==t:print('last:',float(y[6]/p))
