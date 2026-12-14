from results import results,revision
from papers import papers
from collections import Counter
assert set(results)=={p[0] for p in papers}
count=sum(map(len,results.values()))
assert len({r[0] for group in results.values() for r in group})==count
def anchor(key,source,lines):
 pin={
  'determinant-packing':'70d7b8b718c1986cc0dc7dcd98fa77ae3b22be09',
  'quantitative-helly':'0ccad81e7078c74a8c6bec79f84cd58c2c1cc023',
  'dfs-leaves':'a1cdf1ea8135b6a57478e524db8a66a0ed5132c8',
  'graphic-tsp':'1a4408261143c809eb1115caef1a6522d576a206',
  'scored-dfs':'1a4408261143c809eb1115caef1a6522d576a206',
 }.get(key,revision)
 a,b=lines.split('-')
 return f'https://github.com/RobertHildebrand/AI-papers/blob/{pin}/{key}/{source}.tex#L{a}-L{b}'
def highlights(key):
 links=''.join(f'<li><a href="#result-{slug}">{name}</a><p>{text}</p></li>' for slug,kind,name,text,*_ in results[key][:2])
 return f'<div class="highlights"><div class="eyebrow">Selected results</div><ul>{links}</ul><a href="#results-{key}">All {len(results[key])} entries for this paper →</a></div>'
def directory():
 types=Counter(row[1] for rows in results.values() for row in rows)
 opt=''.join(f'<option value="{t}">{t} ({n})</option>' for t,n in types.items())
 projects=''.join(f'<option value="{key}">{title}</option>' for key,_,title,*_ in papers)
 body=f'''<section id="results" class="wrap" hidden aria-label="Theorems and lemmas">
 <h2>Results by paper</h2><p>Selected statements from working drafts. Each source link points to the manuscript version used here. Open questions, assumptions and computational dependencies are labeled.</p>
 <div class="controls"><input type="search" id="query" placeholder="Search all statements" aria-label="Search all statements"><select id="project" aria-label="Paper"><option value="">All papers and notes</option>{projects}</select><select id="kind" aria-label="Result type"><option value="">All types</option>{opt}</select></div>
 <div class="tally"><span id="hits" role="status"></span><button id="reset">Clear filters</button></div>'''
 for key,topic,title,*_ in papers:
  body+=f'<section class="group" data-key="{key}"><h2><a href="#{key}">{title} ↗</a></h2>'
  for slug,kind,name,statement,lines,source in results[key]:
   tag='' if source.startswith('main') else ' · '+source
   body+=f'''<div class="claim" id="result-{slug}" data-kind="{kind}">
 <div class="eyebrow">{kind}{tag}</div><div><h3><a href="#result-{slug}">{name}</a></h3><p>{statement}</p></div>
 <a class="source" href="{anchor(key,source,lines)}" aria-label="Manuscript lines for {name}">Source ↗</a></div>'''
  body+='</section>'
 return body+'</section>'
