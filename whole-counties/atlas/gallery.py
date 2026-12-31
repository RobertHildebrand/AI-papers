from build import *
r=list(csv.DictReader((out/'plans.csv').open()));r.sort(key=lambda a:(a['state'],a['case']))
html="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>County splits · Plan atlas</title>
<style>
*{box-sizing:border-box}body{max-width:1320px;margin:auto;padding:3vw;background:#fbfaf6;color:#17354a;font:16px/1.5 system-ui}h1{font:clamp(38px,5vw,66px)/1.1 Georgia;margin:22px 0}a{color:#116276;text-underline-offset:3px}nav,section{display:flex;flex-wrap:wrap;gap:1em;align-items:center}p{max-width:79ch}input,select{font:inherit;color:inherit;padding:8px;background:white;border:1px solid #aebdbd;border-radius:5px;max-width:100%}section{padding:20px 0;border-bottom:1px solid #cad4d4;margin-bottom:20px}main{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(340px,100%),1fr));gap:18px}article{background:white;border:1px solid #cad4d4;border-radius:8px;overflow:hidden}img{display:block;width:100%;height:auto}article div{padding:12px 16px;font-size:14px}footer{margin:40px 0;font-size:14px}article:target{border-color:#116276}h2{margin:0;font-size:16px}small{color:#416577}strong{color:#146877}
.terms{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(265px,100%),1fr));background:#e8f1ef;border-radius:9px;gap:18px;padding:20px}.terms b{color:#10606a}.terms p{font-size:15px;margin:5px 0 0}details{padding:16px 0 22px}summary{cursor:pointer;font-weight:bold;color:#126871}details h2{font:24px Georgia;margin-top:20px}details p{margin:.6em 0}details:target{scroll-margin-top:18px}
</style><body><nav><a href="../main.pdf">Read the paper</a><a href="https://github.com/RobertHildebrand/AI-papers/tree/main/whole-counties/atlas">Reproduction guide</a></nav>
<h1>County splits · Plan atlas</h1>
<p>Explore 140 plans across 49 states. Each plan keeps as many counties whole as possible, then minimizes the total number of splits among plans that achieve that goal.</p>
<div class="terms">
<div><b>Whole county</b><p>All of the county’s Census blocks belong to one district. That district may also include other counties.</p></div>
<div><b>Divided county</b><p>Two or more districts have blocks in this county. It counts as one divided county, however many districts meet it.</p></div>
<div><b>Number of splits</b><p>Count the distinct districts in each county and subtract one. A county in three districts adds two splits. A whole county adds zero.</p></div>
</div>
<details id="methods"><summary>How the plans work · data, objectives and checks</summary>
<h2>Which plan wins?</h2>
<p>First we minimize the number of divided counties. For example, dividing one county among four districts beats dividing two counties in half each, even though the first plan has three splits and the second has two. If two plans keep the same number whole, the plan with fewer splits wins. A district that enters a county twice still counts only once. Even a block with no residents counts.</p>
<p><b>Extra splits</b> measure the cost of giving whole counties priority. In <a href="map.html?plan=FL_CD">Florida’s congressional plan</a>, we keep 57 of 67 counties whole. The 10 divided counties contribute 23 splits. Minimizing splits alone would give 19, so the cost is four. In 111 of the 140 cases the two objectives agree.</p>
<h2>Which data define a district?</h2>
<p>Each of the 8,112,224 blocks has a population from the <a href="https://www2.census.gov/programs-surveys/decennial/2020/data/01-Redistricting_File--PL_94-171/">2020 Census redistricting files</a>. Neighbors share a boundary in the <a href="https://redistrictingdatahub.org/data/download-data/">Redistricting Data Hub</a> adjacency data, with supplemental links from <a href="https://github.com/AustinLBuchanan/data-downloader/blob/579c5b484644588fedf26635ffdb230e9f060d1a/lat_lon_connecter_2020_block_intracounty_then_intercounty.ipynb">Buchanan’s connector notebook</a>. These reconstructed graphs can differ from the original research files. Lines on screen are simplified from Census TIGER/Line polygons, including water.</p>
<h2>How do we find and check a plan?</h2>
<p>Every block belongs to exactly one district. Each district must be connected by the specified links and fit its chamber’s population limits. We first rule out impossible choices of divided counties using population and connectivity. We then group counties, construct districts block by block and move boundary blocks to balance population. Separate searches bound how many county–district contacts any feasible plan needs. Matching a lower bound with a checked plan establishes a computational optimum. A failed search alone cannot rule out a better plan.</p>
<p>These are research benchmarks. We check assignments, connectivity, population and county scores. Compactness is descriptive. We did not optimize for electoral outcomes or assess legal compliance. See the <a href="../main.pdf">paper and map compendium</a> for the scope of the computational evidence, or <a href="https://github.com/RobertHildebrand/AI-papers/tree/main/whole-counties">reproduce the checks</a>.</p>
<h2>How to explore</h2>
<p>Open a plan and choose Districts or Counties. Hover to preview an area or select it to see the population in each intersection. Choose Streets to load roads and cities from OpenStreetMap. Adjust opacity to reveal the background.</p>
</details>
<nav><b>Download CSV</b><a href="plans.csv">Plans</a><a href="districts.csv">Districts</a><a href="counties.csv">Counties</a><a href="intersections.csv">County–district intersections</a><a href="shape-summary.csv">Compactness</a></nav>
<section><input type="search" id="search" placeholder="State or case ID" aria-label="State or case ID"><select id="chamber" aria-label="Chamber"><option value="">All chambers</option><option value="CD">Congress</option><option value="SS">State Senate or unicameral</option><option value="SH">State House</option></select><select id="statusFilter" aria-label="Extra splits"><option value="">All split costs</option><option value="0">Both optima · 111</option><option value="1">1 extra split · 17</option><option value="2">2 extra splits · 9</option><option value="3">3 extra splits · 2</option><option value="4">4 extra splits · 1</option></select><strong id="count" aria-live="polite">140 plans</strong></section><main>
"""
for a in r:
 k=a['case'];s=k[:2];title=a['state']+' · '+a['chamber'];status=int(a['upper'])-int(a['unrestricted']);assert a['gap']=='0'
 label='Both optima' if not status else str(status)+' extra split'+('s' if status!=1 else '')
 html+=f"""<article id="{k}" data-name="{a['state'].lower()} {k.lower()}" data-ch="{k[3:]}" data-status="{status}"><a href="map.html?plan={k}"><img loading="lazy" width="1600" height="1280" alt="{title}, {a['whole']} whole counties, {a['upper']} splits" src="maps/{k}.png"></a><div><h2>{title}</h2>{a['whole']} whole · {a['upper']} splits · {label}<br>District populations {int(a['min_population']):,}–{int(a['max_population']):,}<br><a href="map.html?plan={k}">Explore map</a> · <a href="maps/{k}.png">PNG</a> · <a href="assignments/{s}.zip">Block CSV ({s} ZIP)</a></div></article>\n"""
html+="""</main><footer>Research benchmarks only. Colors distinguish neighboring districts and repeat across each map. District numbers in the CSV files start at 1. Join GEOID20 as text. These plans include water and unpopulated blocks.<br>This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub. Geometry and population from the US Census Bureau, TIGER/Line 2020.</footer>
<script>
function reveal(){if(location.hash==='#methods')document.getElementById('methods').open=true}reveal();addEventListener('hashchange',reveal);

const [q,c,s]=['search','chamber','statusFilter'].map(id=>document.getElementById(id));
function show(){let n=0;for(const a of document.querySelectorAll('article')){a.hidden=!(a.dataset.name.includes(q.value.trim().toLowerCase())&&(!c.value||a.dataset.ch===c.value)&&(!s.value||a.dataset.status===s.value));if(!a.hidden)n++}document.getElementById('count').textContent=n+(n===1?' plan':' plans')}
for(const f of [q,c,s])f.addEventListener('input',show);show()
</script></body></html>"""
(out/'index.html').write_text(html)
