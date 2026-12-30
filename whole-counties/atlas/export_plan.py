"""Create a two-column block assignment file, e.g. python3 export_plan.py FL_CD florida.csv"""
from pathlib import Path
import argparse,csv,zipfile,io,hashlib,array,sys
base=Path(__file__).resolve().parent
plans={r['case']:r for r in csv.DictReader((base/'plans.csv').open())}
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('case',choices=sorted(plans))
parser.add_argument('output',type=Path)
args=parser.parse_args()
x=array.array('H');prev=''
with zipfile.ZipFile(base/'assignments'/(args.case[:2]+'.zip')) as z,args.output.open('x',newline='') as f:
 w=csv.writer(f);w.writerow(['GEOID20','DISTRICT'])
 for r in csv.DictReader(io.TextIOWrapper(z.open(args.case[:2]+'.csv'))):
  a=r['GEOID20'];j=int(r[args.case])
  if len(a)!=15 or not a.isdigit() or a<=prev:raise ValueError('Unexpected block order')
  w.writerow([a,j]);x.append(j-1);prev=a
if sys.byteorder=='big':x.byteswap()
if hashlib.sha256(x.tobytes()).hexdigest()!=plans[args.case]['sha256']:raise ValueError('Assignment checksum mismatch')
print(len(x),'blocks exported. Label checksum matches.')
