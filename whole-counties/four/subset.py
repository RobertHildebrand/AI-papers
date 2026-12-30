exec(open('strong.py').read().split("exec(('def project")[0])
exec(('def project'+open('project.py').read().split('def project')[1].split(' R=gen')[0]).replace('global H,W','global H,W,dummy,B'))
project(212,0)
R=gen(H,W,B,L,U,20,100000)
if __name__=='__main__':
 print('dummy',dummy,W[0]/U)
 print('pure',[(C,round(p/U,3)) for C,p in R if not C&B])
 print('max',[(j,round(W[j]/U,2),sum(j in C for C,p in R),sum(C&B=={0} and j in C for C,p in R)) for j in H])
