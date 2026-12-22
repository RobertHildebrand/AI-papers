"""Run from lean/ after bash verify.sh > fresh.log, passing fresh.log."""
import re,sys
from pathlib import Path
r=Path(sys.argv[1] if len(sys.argv)>1 else 'replay.log').read_text()
assert 'error:' not in r and 'sorryAx' not in r
files=list(Path('.').glob('*.lean'))
assert {p.stem for p in files}==set(re.findall(r'^Checking (\w+)',r,re.M))
index={tuple(x.split('\t')) for x in Path('index.tsv').read_text().splitlines()[1:]}
source=set()
for p in files:
 for i,l in enumerate(p.read_text().splitlines(),1):
  h=re.match(r'^(theorem|lemma) ([^ (]+)',l)
  if h: source.add((('Sector.' if 'namespace Sector' in p.read_text() else 'Param.' if 'namespace Param' in p.read_text() else 'Body.' if 'namespace Body' in p.read_text() else 'Grid.')+h[2],p.name,str(i)))
assert index==source,index^source
names={x[0] for x in index}
reports=re.findall(r"'((?:Grid|Body|Param|Sector)\.[^']+)' depends on axioms: \[([^\]]+)\]",r)
found={x for x,y in reports}
found.update(re.findall(r"'((?:Grid|Body|Param|Sector)[.][^']+)' does not depend on any axioms",r))
assert names==found, names^found
types=set(re.findall(r'^@?((?:Grid|Body|Param|Sector)\.[^ \n]+) ',r,re.M))
assert names<=types,names-types
axioms={x.strip() for _,y in reports for x in y.split(',')}
assert axioms<={'propext','Classical.choice','Quot.sound'},axioms
print(len(files),'modules,',len(names),'theorem types and axiom reports.',sorted(axioms))
