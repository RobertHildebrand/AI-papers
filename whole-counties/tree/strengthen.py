exec(open('tight.py').read())
for i in map(int,sys.argv[1:]):
 setup(rows[i])
 for j,A in enumerate(json.load(open('sets/'+str(i)+'.json'))):
  B=set(A)
  print(rows[i]['case'],j)
  b,sol=flow(B,gen(H,W,B,L,U,1),cap-1,300)
  json.dump([[A,b,list(map(sorted,sol))]],open(f'tight/{i}-{j}.json','w'))
