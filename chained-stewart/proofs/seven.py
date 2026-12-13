from search import *
for _,x in [(0,[.26543921,-.1216532,.33683171,.00292856,-.03826116,.06234739,.7]),(5,[.26606234,-.12266974,.33510413,.00002301,-.00708667,.0115323,.84]),(10,[.26310336,-.12898207,.33528387,.00009801,.0118811,-.01939894,.975])]:
 m=7
 def g(y):
  t=model(y,m); t[:12]+=.000009998;return t
 r=minimize(lambda y:y[-1],x,method='SLSQP',constraints={'type':'ineq','fun':g},options=dict(ftol=1e-12,maxiter=300))
 a=r.x;q=Rotation.from_rotvec(a[3:6]).as_quat()
 print(m,a[-1]*500,g(a).min(),model(a,m,True,True)[1][1])
 print(' '.join('%.13f'%v for v in a[:3]),' '.join('%.13f'%v for v in q[:3]/q[3]))
