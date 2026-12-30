from build import refs
import json,subprocess,concurrent.futures,os,zipfile
os.makedirs('raw',exist_ok=True)
def get(t):
 s,v=t;a=v[0][0][:2];p='raw/'+a+'.zip'
 if not os.path.exists(p):
  r=subprocess.run(['curl','--retry','3','-fsSL','https://www2.census.gov/geo/tiger/TIGER2020/TABBLOCK20/tl_2020_'+a+'_tabblock20.zip','-o',p+'.part'])
  if r.returncode or not zipfile.is_zipfile(p+'.part'):print('fail',s);return
  os.rename(p+'.part',p)
 print(s,a,os.path.getsize(p))
with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(get,sorted(refs.items())))
