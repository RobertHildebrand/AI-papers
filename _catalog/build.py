"""Run python3 _catalog/build.py from AI-papers to rebuild the static catalog."""
from pathlib import Path
from hashlib import sha256

def asset(path):
 return path + "?v=" + sha256(Path(path).read_bytes()).hexdigest()[:10]

from papers import papers
import cards
from indexer import directory,highlights,count
base='https://github.com/RobertHildebrand/AI-papers'
icons={'go':'M5 15 15 5M5 5h10v10','doc':'M4 2h8l4 4v12H4z M11 2v5h5 M7 10h6 M7 13h5','search':'M14 14l4 4 M15 9a6 6 0 1 1-12 0 6 6 0 1 1 12 0','down':'M5 8l5 5 5-5','link':'M8 13l-1 1a3 3 0 1 1-4-4l4-4a3 3 0 0 1 4 0 M12 7l1-1a3 3 0 1 1 4 4l-4 4a3 3 0 0 1-4 0 M7 11l6-2'}
def icon(name):
 return f'<svg aria-hidden="true" viewBox="0 0 20 20" width="18" height="18" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"><path d="{icons[name]}"/></svg>'
def link(key,path,label):
 mode='tree' if '.' not in path else 'blob'
 if path in ('main.pdf','main.tex','citation.bib') and key in ('graphic-tsp','scored-dfs','dfs-leaves','determinant-packing'):
  return f'<a href="{key}/{path}">{label}</a>'
 return f'<a href="{base}/{mode}/main/{key}/{path}">{label}</a>'
lean_paths={k:'lean' for k in ('gradient-polytopes','lattice-flags','slope-theorem','quasiconvex-ip','graphic-tsp')}
lean_paths['determinant-packing']='lean'
lean_paths['scored-dfs']='ScoredDFS.lean'
# Keep the original lead article and present the other graph papers together.
ordered = sorted(papers, key=lambda p: p[0]!='graphic-tsp')
insert = next(i for i, p in enumerate(ordered) if p[1] != 'Graph algorithms')
catalog = ordered[:insert] + cards.entries + ordered[insert:]
ids = [item['id'] if isinstance(item,dict) else item[0] for item in catalog]
assert len(ids) == len(set(ids))
lean_count = len(lean_paths) + sum(any(label.startswith('Lean') for _,label in item['links']) for item in cards.entries)
out=f'''<!doctype html>
<!-- Edit _catalog/ and run python3 -B _catalog/build.py. This file is generated. -->
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>AI-generated papers · Robert Hildebrand</title>
<meta name="description" content="Research drafts in graph algorithms, discrete geometry, integer programming, complexity and cutting planes. Browse key lemmas, proof ideas, code and formalizations.">
<link rel="icon" href="mark.svg"><link rel="stylesheet" href="{asset('catalog.css')}"><script defer src="{asset('catalog.js')}"></script></head>
<body id="top"><a href="#papers" class="skip">Skip to papers</a>
<header><nav class="wrap"><a href="#top" class="brand"><img alt="" src="mark.svg" width="31" height="31">Robert Hildebrand</a><a href="{base}" class="repo">GitHub<span>repository</span> {icon("go")}</a></nav></header>
<main><div class="band"><div class="wrap hero"><div class="intro">
<div class="eyebrow">Discrete mathematics &amp; optimization</div>
<h1>AI-generated <em>papers</em></h1>
<p>Explore the questions, key lemmas and proof ideas behind these working drafts in graph algorithms, integer programming and discrete geometry.</p>
<div class="stats"><b>{len(catalog)}</b> entries <i></i> <b>4</b> companion notes <i></i> <b>{lean_count}</b> Lean projects</div><a class="jump" href="#results">Browse the {count} results &amp; questions →</a> <a class="jump robotics" href="#robotics">Robotics &amp; videos →</a></div>
<img class="solid" src="solid.svg" alt="Projection of the convex hull of the 24 signed permutations of (2, 1, 1)" width="480" height="328"></div></div>
<div id="switcher" class="wrap"><a href="#papers">Papers</a><a href="#results">Theorems &amp; lemmas <span>{count}</span></a></div>
<section class="wrap" id="papers" aria-label="Paper catalog">
<div class="tools"><div class="tabs" role="group" aria-label="Filter by topic">'''
for i,name in enumerate(['All papers','Geometry','Cutting planes','Integer programming','Complexity','Graph algorithms','Robotics','Open problems']):
 out+=f'<button type="button" aria-pressed="{str(i==0).lower()}">{name}</button>'
out+=f'''</div><label class="search">{icon("search")}<input type="search" aria-label="Search papers and lemmas" placeholder="Search papers &amp; lemmas"></label></div>
<div id="result" role="status"></div><div id="empty" hidden>No matching papers. <button type="button">Clear filters</button></div>
<noscript>All papers are listed below. Turn on JavaScript to search or filter them.</noscript>'''
for i,item in enumerate(catalog,1):
 if isinstance(item,dict):
  if item['id']=='chained-stewart':out+='<div id="robotics"></div>'
  out+=cards.render(item,i,icon('doc')+' ')
  continue
 key,topic,title,summary,result,steps,scope,notes=item
 tex='main-online-revised.tex' if key.startswith('matching') else 'main.tex'
 actions=[]
 if tex=='main.tex': actions.append(link(key,'main.pdf',icon('doc')+' PDF'))
 actions.append(link(key,tex,'LaTeX'))
 if key not in ('triangle-closure','gradient-polytopes'):actions.append(link(key,'citation.bib','BibTeX'))
 if key in lean_paths:actions.append(link(key,lean_paths[key],'Lean'))
 if key=='graphic-tsp':actions.append(link(key,'lean/TSP/Epsilon.lean','Lean for Theorem 1A'))
 checks={'scored-dfs':'check_scored.py','lattice-flags':'check-edges.py','gradient-polytopes':'example.py','quantitative-helly':'code','reverse-convex-eth':'verify_reduction.py'}
 if key=='dfs-leaves':actions.extend([link(key,'check_leaves.py','DFS checker'),link(key,'check_repair.py','Matching checker')])
 if key in checks:actions.append(link(key,checks[key],'Code'))
 if key in cards.links:actions.append(cards.actions(cards.links[key]))
 label='Proof step' if key in ('slope-theorem','graphic-tsp','dfs-leaves') else 'Key lemma'
 out+=f'''<article id="{key}" data-topic="{topic}"><div class="entry">
 <div class="number">{i:02d}</div><div class="copy"><div class="topic">{topic}</div>
 <h2><a href="#{key}">{title}</a></h2><p>{summary}</p>
 <div class="actions">{' '.join(actions)}</div></div>
 <aside><div class="eyebrow">{label}</div><h3>{steps[0][0]}</h3><p>{steps[0][1]}</p></aside></div>
 {highlights(key)}
 <details><summary><span>Results &amp; proof ideas</span><span>Close details</span>{icon("down")}</summary>
 <div class="more"><div><h3>Main result</h3><p>{result}</p></div><div><h3>{steps[1][0]}</h3><p>{steps[1][1]}</p></div>
 <div class="wide"><h3>Scope and verification</h3><p>{scope}</p></div>'''
 if notes:
  out+='<div class="wide"><h3>Companion notes</h3>'
  for file,name,desc in notes:
   out+=f'<div class="note">{link(key,file+".pdf",name+" ↗")} {link(key,file+".tex","LaTeX")}<p>{desc}</p></div>'
  out+='</div>'
 out+=f'</div></details></article>'
out+=f'''</section>{directory()}</main><footer><div class="wrap"><div><h3>About this collection</h3>
<p>This collection includes AI-generated and AI-assisted working drafts. These drafts await independent review. The Astra 6.3 papers have not been carefully checked. The summaries describe the arguments in the manuscripts. Formal checks cover only the statements documented in each project.</p><a href="{base}/pulls">Contribute a correction {icon("go")}</a></div><a href="#top">Back to top ↑</a></div></footer></body></html>'''
Path('index.html').write_text(out+'\n')
