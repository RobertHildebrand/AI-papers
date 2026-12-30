exec(open('tight.py').read())
setup(rows[5]);B=D.copy()
b,sol=flow(B,gen(H,W,B,L,U,1),88,235)
json.dump([[sorted(B),b,list(map(sorted,sol))]],open('tight/5-0.json','w'))
