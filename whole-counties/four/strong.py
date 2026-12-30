exec(open('project.py').read().split("def project")[0])
exec(open('prune.py').read())
rng=random.Random(314)
exec(('def model'+open('guarded.py').read().split('def model')[1].split('import contact')[0]).replace('max(2,(W','max(1 if i in dummy else 2,(W').replace(' obj=gp.quicksum(Q)-S',' obj=gp.quicksum(Q)-S-sum(gp.quicksum(inc[a]) for a in dummy)').replace('if relax and t<S:', 'if relax and t<len(D):').replace('m.Params.Seed=', 'm.Params.MIPFocus=2;m.Params.Seed='))
exec(('def project'+open('project.py').read().split('def project')[1].split(' R=gen')[0]).replace('global H,W','global H,W,dummy')+'''
 R=gen(H,W,B,L,U,t,100000)
 print('COLS',j,len(R))
 R=prune(R,B)
 b,sol=model(B,R,t,sec,True,cap-1)
 print('BOUND',j,b,len(R),sorted(B-D-dummy.keys()),[sorted(v) for v in sol if len(v)>1])
''')
if __name__=='__main__':
 t=int(sys.argv[1])
 for j in map(int,sys.argv[2:]):project(j,390)
