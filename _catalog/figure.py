"""Orthographic projection of the convex hull of the signed permutations of (2,1,1)."""
from itertools import product,permutations
from math import sin,cos,atan2,pi
from pathlib import Path
from collections import defaultdict
def proj(p):
 x,y,z=p
 a,b=.58,.41
 return (240+55*(cos(a)*x-sin(a)*y),164+55*(sin(b)*(sin(a)*x+cos(a)*y)-cos(b)*z),cos(b)*(sin(a)*x+cos(a)*y)+sin(b)*z)
def pt(p):
 x,y,_=proj(p)
 return f'{x:.2f},{y:.2f}'
P=sorted(set(permutations((2,1,1))))
P=[tuple(a*b for a,b in zip(v,s)) for v in P for s in product([-1,1],repeat=3)]
svg=['''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 480 328">
<defs>
<pattern id="dots" width="18" height="18" patternUnits="userSpaceOnUse"><circle cx="6" cy="2" r="1.1" fill="#98b5f8"/></pattern>
<pattern id="hatch" width="5" height="5" patternTransform="rotate(32)" patternUnits="userSpaceOnUse"><path d="M0 0V5" stroke="#2054d6" stroke-width="1"/></pattern>
<radialGradient id="halo"><stop stop-color="white"/><stop offset="1" stop-color="white" stop-opacity="0"/></radialGradient>
<mask id="fade"><ellipse cx="240" cy="164" rx="260" ry="188" fill="url(#halo)"/></mask></defs>
<rect width="480" height="328" fill="url(#dots)" mask="url(#fade)"/>''']
edges=defaultdict(bool)
front=set()
for n in product([-1,0,1],repeat=3):
 if not any(n):continue
 dot=lambda p:sum(a*b for a,b in zip(p,n))
 F=[p for p in P if dot(p)==max(map(dot,P))]
 if len(F)<3:continue
 x,y,_=proj([sum(i)/len(F) for i in zip(*F)])
 F.sort(key=lambda p:atan2(proj(p)[1]-y,proj(p)[0]-x))
 visible=proj(n)[2]>0
 if visible:
  front.update(F)
  color=['#adc7ff','#d4e3ff','#f5f8ff'][n[2]+1]
  points=' '.join(map(pt,F))
  svg.append(f'<polygon points="{points}" fill="{color}" opacity=".73"/>')
  if n[0]>0 and n[2]<=0: svg.append(f'<polygon points="{points}" fill="url(#hatch)" opacity=".63"/>')
 for p,q in zip(F,F[1:]+F[:1]):edges[tuple(sorted((p,q)))]|=visible
for v in [(4,0,0),(0,4,0),(0,0,2.95)]:
 svg.append(f'<path d="M{pt([-x for x in v])}L{pt(v)}" fill="none" stroke="#759af2" stroke-dasharray="3 5"/>')
for (p,q),vis in sorted(edges.items(),key=lambda t:t[1]):
 style='stroke="#1447c9" stroke-width="1.8"' if vis else 'stroke="#789af1" stroke-width="1.1" stroke-dasharray="5 4"'
 svg.append(f'<path d="M{pt(p)}L{pt(q)}" {style}/>')
for p in P:
 x,y,_=proj(p)
 color,r=('#123dba',3.7) if p in front else ('#7c9bea',2.8)
 svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}"/>')
Path('solid.svg').write_text('\n'.join(svg+['</svg>'])+'\n')
