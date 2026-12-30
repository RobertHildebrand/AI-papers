import lex
from lex import *
def loadlocal(s):
 if not Path('../portfolio/RDH-adjacency.zip').is_file():
  return load(s)[:3]
 with zipfile.ZipFile('../portfolio/RDH-adjacency.zip') as z:
  from itertools import accumulate
  ids=['%015d'%i for i in accumulate(array.array('Q',lzma.decompress(z.read(s+'.ids.xz'))))]
  with lzma.open(z.open('packed/'+s+'.xz')) as f:G,b=readgraph(f,ids)
 with zipfile.ZipFile('../portfolio/frozen140-inputs.zip') as z:p=list(array.array('I',lzma.decompress(z.read('replaydata/'+s.upper()))))
 return G,ids,p
