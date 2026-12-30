exec(open('flow.py').read())
def run(i,sec):
 global rng
 r=rows[i];setup(r);rng=random.Random(211+i)
 case=r['case'];t=clock();records=[]
 sets=list(masks())
 print(case,len(sets))
 for j,B in enumerate(sets):
  print(case,j,flush=True)
  try:R=gen(H,W,B,L,U,1,180000)
  except OverflowError:return
  b,sol=flow(B,R,cap-1,sec)
  records.append([sorted(B),b,[sorted(C) for C in sol]])
  Path('proof/'+case+'.json').write_text(json.dumps(records))
 print('DONE',case,min(x[1] for x in records),cap,round(clock()-t,2))
for i in sys.argv[1:]:run(int(i),90)
