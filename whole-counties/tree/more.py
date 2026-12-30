exec(open('pool.py').read().split("if __name__")[0])
for arg in sys.argv[1:]:
 i,j,pct,s=map(int,arg.split(','))
 try:
  b,sol=pool(i,j,pct,s)
  print('RES',arg,b,cap)
  json.dump([i,j,pct,b,list(map(sorted,sol))],open('more/'+arg+'.json','w'))
 except OverflowError:print('too big',arg)
