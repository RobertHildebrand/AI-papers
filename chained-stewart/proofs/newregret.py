from search import *
def constraints(x):
 a=model(np.r_[x[:6],(348.76084+x[6])/500],0)
 a[:12]+=.000009998
 b=model(np.r_[x[:6],(485.10546+x[6])/500],10)
 return np.r_[a,b[-24:]]
for x in [[.26543921,-.1216532,.33683171,.00292856,-.03826116,.06234739,30],[.26606234,-.12266974,.33510413,.00002301,-.00708667,.0115323,30],[.26310336,-.12898207,.33528387,.00009801,.0118811,-.01939894,30]]:
 r=minimize(lambda y:y[-1],x,method='SLSQP',constraints={'type':'ineq','fun':constraints},options=dict(ftol=1e-11,maxiter=300))
 a=r.x;q=Rotation.from_rotvec(a[3:6]).as_quat()
 print(a[-1],constraints(a).min(),[abs(model(a,m,True,True)[1]).max() for m in [0,10]])
 print(' '.join('%.13f'%v for v in a[:3]),' '.join('%.13f'%v for v in q[:3]/q[3]))
