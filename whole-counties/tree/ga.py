exec(open('tight.py').read())
setup(rows[2])
for j in map(int,sys.argv[1:]):
 A=json.load(open('sets/2.json'))[j];B=set(A)
 print(A)
 R=gen(H,W,B,L,U,1,170000)
 b,sol=flow(B,R,cap-1,280)
 json.dump([[A,b,list(map(sorted,sol))]],open(f'tight/2-{j}.json','w'))
