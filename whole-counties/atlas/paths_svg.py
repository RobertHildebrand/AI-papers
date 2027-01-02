from render import MP,np
def path(p):
 # Display coordinates in units of ten metres. Original blocks control all scores.
 v=p.vertices
 rings=np.split(v,np.flatnonzero(p.codes==MP.MOVETO)[1:])
 z=[]
 for r in rings:
  if len(r)>6:
   from shapely import LineString
   u=np.asarray(LineString(r).simplify(.035,preserve_topology=False).coords)
   if len(u)>3:r=u
  r=np.rint(r*[100,-100]).astype(int)
  z.append('M'+' '.join('%d,%d'%(x,y) for x,y in r[:-1])+'Z')
 return ''.join(z)
