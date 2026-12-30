from build import *
r=list(csv.DictReader((out/'plans.csv').open()));r.sort(key=lambda a:(a['state'],a['case']))
html="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>County splits · Plan atlas</title>
<style>
*{box-sizing:border-box}body{max-width:1320px;margin:auto;padding:3vw;background:#fbfaf6;color:#17354a;font:16px/1.5 system-ui}h1{font:clamp(38px,5vw,66px)/1.1 Georgia;margin:22px 0}a{color:#116276;text-underline-offset:3px}nav,section{display:flex;flex-wrap:wrap;gap:1em;align-items:center}p{max-width:79ch}input,select{font:inherit;color:inherit;padding:8px;background:white;border:1px solid #aebdbd;border-radius:5px;max-width:100%}section{padding:20px 0;border-bottom:1px solid #cad4d4;margin-bottom:20px}main{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(340px,100%),1fr));gap:18px}article{background:white;border:1px solid #cad4d4;border-radius:8px;overflow:hidden}img{display:block;width:100%;height:auto}article div{padding:12px 16px;font-size:14px}footer{margin:40px 0;font-size:14px}article:target{border-color:#116276}h2{margin:0;font-size:16px}small{color:#416577}strong{color:#146877}
</style><body><nav><a href="../main.pdf">Read the paper</a><a href="https://github.com/RobertHildebrand/AI-papers/tree/main/whole-counties/atlas">Reproduction guide</a></nav>
<h1>County splits · Plan atlas</h1>
<p>140 computational plans across 49 states. Each keeps the maximum number of counties whole on the reconstructed graph. A county meeting three districts contributes two splits. The interval on an open case runs from its lower bound to the score of the map shown.</p>
<nav><b>Download CSV</b><a href="plans.csv">Plans</a><a href="districts.csv">Districts</a><a href="counties.csv">Counties</a><a href="intersections.csv">County–district intersections</a></nav>
<section><input type="search" id="search" placeholder="State or case ID" aria-label="State or case ID"><select id="chamber" aria-label="Chamber"><option value="">All chambers</option><option value="CD">Congress</option><option value="SS">State Senate or unicameral</option><option value="SH">State House</option></select><select id="statusFilter" aria-label="Optimality"><option value="">All results</option><option value="closed">Proven optimum</option><option value="open">Open interval</option></select><strong id="count" aria-live="polite">140 plans</strong></section><main>
"""
for a in r:
 k=a['case'];s=k[:2];title=a['state']+' · '+a['chamber'];status='closed' if a['gap']=='0' else 'open'
 html+=f"""<article id="{k}" data-name="{a['state'].lower()} {k.lower()}" data-ch="{k[3:]}" data-status="{status}"><a href="map.html?plan={k}"><img loading="lazy" width="1600" height="1280" alt="{title}, {a['whole']} whole counties, {a['upper']} splits" src="maps/{k}.png"></a><div><h2>{title}</h2>District populations {int(a['min_population']):,}–{int(a['max_population']):,}<br><a href="map.html?plan={k}">Explore map</a> · <a href="maps/{k}.png">PNG</a> · <a href="assignments/{s}.zip">Block CSV ({s} ZIP)</a></div></article>\n"""
html+="""</main><footer>Research benchmarks only. Colors distinguish neighboring districts and repeat across each map. District numbers in the CSV files start at 1. Join GEOID20 as text. These plans include water and unpopulated blocks.<br>This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub. Geometry and population from the US Census Bureau, TIGER/Line 2020.</footer>
<script>
const [q,c,s]=['search','chamber','statusFilter'].map(id=>document.getElementById(id));
function show(){let n=0;for(const a of document.querySelectorAll('article')){a.hidden=!(a.dataset.name.includes(q.value.trim().toLowerCase())&&(!c.value||a.dataset.ch===c.value)&&(!s.value||a.dataset.status===s.value));if(!a.hidden)n++}document.getElementById('count').textContent=n+(n===1?' plan':' plans')}
for(const f of [q,c,s])f.addEventListener('input',show);show()
</script></body></html>"""
(out/'index.html').write_text(html)
