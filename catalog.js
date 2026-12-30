const subjects = {
  "whole-counties": {"authors": "Robert Hildebrand · OpenAI Codex", "topics": ["Applied optimization", "Integer programming", "Graph algorithms"], "keywords": ["political districting", "county splits", "branch and cut", "local search"], "aliases": "redistricting census blocks apportionment county preservation lexicographic optimization"},
  "restricted-domains": {"authors": "Robert Hildebrand · OpenAI Codex", "topics": ["Integer programming", "Geometry", "Complexity"], "keywords": ["parametric linear programming", "critical regions", "integer grids", "convex geometry"], "aliases": "multiparametric LP polyhedral domains ordered parameters lattice polytopes"},
  "carrycount": {"authors": "Robert Hildebrand · OpenAI Codex", "topics": ["Integer programming", "Complexity", "Applied optimization"], "keywords": ["integer points", "order polytopes", "contingency tables", "dynamic programming"], "aliases": "lattice point counting Ehrhart Birkhoff integer programming sensitivity analysis crew scheduling"},
  "lot-streaming": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Applied optimization",
      "Complexity",
      "Integer programming"
    ],
    "keywords": [
      "lot streaming",
      "hybrid flow shops",
      "scheduling",
      "makespan",
      "computational complexity"
    ],
    "aliases": "sublots parallel machines production planning discrete convexity partition"
  },
  "coordinate-descent": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Applied optimization"
    ],
    "keywords": [
      "coordinate descent",
      "random permutations",
      "spectral radius",
      "tight frames"
    ],
    "aliases": "randomized algorithms Gauss Seidel covariance Hessian sampling without replacement"
  },
  "splittable-packing": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Applied optimization",
      "Integer programming"
    ],
    "keywords": [
      "bin packing",
      "pure Nash equilibria",
      "approximation algorithms",
      "cost sharing"
    ],
    "aliases": "integer splittable bin packing Nash equilibrium approximation price order network games proportional cost sharing ISBP"
  },
  "universal-gmi": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Cutting planes",
      "Integer programming"
    ],
    "keywords": [
      "Gomory cuts",
      "split closure",
      "Hilbert bases",
      "subdeterminants"
    ],
    "aliases": "GMI GMIC rank one aggregation multipliers right hand sides universal split directions"
  },
  "jointly-optimal-cuts": {
    "authors": "Robert Hildebrand · Yuan Zhou",
    "topics": [
      "Cutting planes",
      "Integer programming"
    ],
    "keywords": [
      "group cuts",
      "cut selection",
      "union volume",
      "Lean"
    ],
    "aliases": "cyclic group Gomory GMI minimal valid functions jointly optimal cutting planes"
  },
  "graphic-tsp": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Graph algorithms"
    ],
    "keywords": [
      "graphic TSP",
      "approximation algorithms",
      "cut LP",
      "star matchings"
    ],
    "aliases": "travelling traveling salesman tours Gupta DFS integrality gap subtour relaxation"
  },
  "dfs-leaves": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Graph algorithms"
    ],
    "keywords": [
      "depth-first search",
      "regular graphs",
      "path TSP",
      "multi-depot routing"
    ],
    "aliases": "DFS traveling travelling salesman parity repair perfect matching leaf bounds"
  },
  "scored-dfs": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Graph algorithms"
    ],
    "keywords": [
      "depth-first search",
      "graphic TSP",
      "leaf bounds",
      "traversal order"
    ],
    "aliases": "DFS traveling travelling salesman tour approximation algorithms"
  },
  "tutte-four-flow": {
    "topics": [
      "Graph algorithms"
    ],
    "keywords": [
      "Tutte conjecture",
      "nowhere-zero flows",
      "Petersen minors",
      "snarks"
    ],
    "aliases": "4-flow four-flow graph coloring cubic graphs computer assisted proof"
  },
  "chained-stewart": {
    "topics": [
      "Robotics",
      "Applied optimization"
    ],
    "keywords": [
      "Stewart platforms",
      "motion planning",
      "parallel robots",
      "force bounds"
    ],
    "aliases": "kinematics trajectory optimization locomotion hexapod",
    "companions": [
      {
        "title": "Global force bounds and the cost of fixing a Stewart platform pose before loading",
        "keywords": [
          "robust pose selection",
          "force bounds",
          "Stewart platforms"
        ],
        "pdf": "chained-stewart/gallery/papers/Stewart-bounds.pdf"
      },
      {
        "title": "When can a robot move without raising the peak force on its legs?",
        "keywords": [
          "motion planning",
          "peak force",
          "Stewart platforms"
        ],
        "pdf": "chained-stewart/gallery/papers/Stewart-extension.pdf"
      },
      {
        "title": "A convex set of terminal poses admitting globally force-optimal motion",
        "keywords": [
          "convexity",
          "reachable workspace",
          "Stewart platforms"
        ],
        "pdf": "chained-stewart/gallery/papers/Workspace.pdf"
      },
      {
        "title": "Three ways to carry five kilograms",
        "keywords": [
          "payload capacity",
          "robot design",
          "Stewart platforms"
        ],
        "pdf": "chained-stewart/gallery/papers/Assembler.pdf"
      }
    ]
  },
  "truss-assembly": {
    "topics": [
      "Robotics",
      "Applied optimization",
      "Integer programming",
      "Complexity"
    ],
    "keywords": [
      "truss assembly",
      "structural rigidity",
      "crew scheduling",
      "branch and bound"
    ],
    "aliases": "robotic construction bridge optimization integer programming NP hardness sequencing",
    "companions": [
      {
        "title": "Certifying a robotic assembly plan",
        "keywords": [
          "optimality certificates",
          "arch bridges",
          "truss assembly"
        ],
        "pdf": "truss-assembly/papers/Planner.pdf"
      },
      {
        "title": "How many robots does a truss need?",
        "keywords": [
          "temporary supports",
          "team size",
          "truss assembly"
        ],
        "pdf": "truss-assembly/papers/Robots.pdf"
      },
      {
        "title": "Sequential truss assembly under load",
        "keywords": [
          "dynamic programming",
          "structural rigidity",
          "assembly sequencing"
        ],
        "pdf": "truss-assembly/papers/assembly.pdf"
      }
    ]
  },
  "open-problems": {
    "topics": [
      "Open problems"
    ],
    "keywords": [
      "open conjectures",
      "optimization",
      "discrete geometry",
      "combinatorics"
    ],
    "aliases": "unsolved problems open questions survey catalogue"
  },
  "binary-quotient-cuts": {
    "topics": [
      "Cutting planes",
      "Integer programming"
    ],
    "keywords": [
      "group cuts",
      "binary quotients",
      "separation",
      "approximation ratios"
    ],
    "aliases": "finite groups GF(2) cutting planes hierarchy"
  },
  "quadratic-free": {
    "topics": [
      "Geometry",
      "Cutting planes",
      "Applied optimization"
    ],
    "keywords": [
      "quadratic-free sets",
      "prescribed facets",
      "null cones",
      "spherical maps"
    ],
    "aliases": "S-free sets nonlinear optimization maximal valid inequalities"
  },
  "maximum-capture": {
    "topics": [
      "Applied optimization",
      "Integer programming"
    ],
    "keywords": [
      "facility location",
      "logit choice",
      "maximum capture",
      "outer approximation"
    ],
    "aliases": "mixed integer nonlinear programming MINLP retail market share tangent cuts computational experiments"
  },
  "rank-one-iqp": {
    "topics": [
      "Complexity",
      "Integer programming"
    ],
    "keywords": [
      "quadratic programming",
      "parameterized hardness",
      "k-Clique",
      "rank one"
    ],
    "aliases": "IQP indefinite QP nonconvex optimization W[1] negative eigenvalue"
  },
  "graver-circuit": {
    "topics": [
      "Integer programming"
    ],
    "keywords": [
      "Graver bases",
      "circuits",
      "augmentation",
      "multiple-choice knapsack"
    ],
    "aliases": "arithmetic neighborhoods local search proximity integer kernels"
  },
  "infinite-group": {
    "topics": [
      "Cutting planes",
      "Integer programming",
      "Complexity"
    ],
    "keywords": [
      "infinite group problem",
      "extreme functions",
      "additivity",
      "slope counts"
    ],
    "aliases": "Gomory Johnson GJ facets cut generating functions binary complexity"
  },
  "lattice-flags": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Geometry"
    ],
    "keywords": [
      "lattice polytopes",
      "vertex bounds",
      "flag vectors",
      "normalized volume"
    ],
    "aliases": "convex geometry Andrews three dimensional edges f-vector",
    "companions": [
      {
        "title": "A polar proof of Andrews’ vertex bound",
        "keywords": [
          "polar duality",
          "vertex bounds",
          "lattice polytopes"
        ],
        "pdf": "lattice-flags/andrews-linear.pdf"
      },
      {
        "title": "A polar bound for the entire flag vector",
        "keywords": [
          "polar duality",
          "flag vectors",
          "lattice polytopes"
        ],
        "pdf": "lattice-flags/flag-bound.pdf"
      },
      {
        "title": "An octagon obstruction to a sharp lattice flag bound",
        "keywords": [
          "octagons",
          "flag vectors",
          "lattice polytopes"
        ],
        "pdf": "lattice-flags/sharp-flags.pdf"
      },
      {
        "title": "Flag bounds for lattice polytopes",
        "keywords": [
          "simple polytopes",
          "octagons",
          "lattice polytopes"
        ],
        "pdf": "lattice-flags/flags-reviewed.pdf"
      }
    ]
  },
  "quantitative-helly": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Geometry",
      "Integer programming"
    ],
    "keywords": [
      "Helly numbers",
      "lattice points",
      "additive energy",
      "slicing"
    ],
    "aliases": "Doignon Bell Scarf quantitative Helly theorem midpoint triples convexity"
  },
  "gradient-polytopes": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Cutting planes",
      "Geometry",
      "Integer programming"
    ],
    "keywords": [
      "gradient polytopes",
      "sequential merges",
      "group cuts",
      "facets"
    ],
    "aliases": "Gomory Johnson infinite group problem minimal valid functions piecewise linear extremality"
  },
  "slope-theorem": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Cutting planes",
      "Geometry",
      "Integer programming"
    ],
    "keywords": [
      "slope theorem",
      "group cuts",
      "subadditivity",
      "extreme functions"
    ],
    "aliases": "Gomory Johnson infinite group problem k+1 piecewise linear facets"
  },
  "triangle-closure": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Cutting planes",
      "Geometry",
      "Integer programming"
    ],
    "keywords": [
      "triangle closure",
      "lattice-free sets",
      "intersection cuts",
      "facet bounds"
    ],
    "aliases": "corner polyhedron two-row valid inequalities rays"
  },
  "cubic-values": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Integer programming",
      "Complexity"
    ],
    "keywords": [
      "cubic optimization",
      "integer certificates",
      "fixed dimension",
      "encoding length"
    ],
    "aliases": "polynomial optimization complexity nonlinear NP four variables"
  },
  "quasiconvex-ip": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Integer programming",
      "Geometry",
      "Complexity"
    ],
    "keywords": [
      "quasiconvex polynomials",
      "separation oracles",
      "ellipsoids",
      "fixed dimension"
    ],
    "aliases": "Lenstra Hildebrand Koppe polynomial integer minimization"
  },
  "reverse-convex-eth": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Complexity",
      "Integer programming"
    ],
    "keywords": [
      "exponential time hypothesis",
      "reverse convexity",
      "k-Clique",
      "hyperplane covers"
    ],
    "aliases": "ETH lower bounds parameterized hardness integer feasibility"
  },
  "matching-milef-revision": {
    "topics": [
      "Complexity",
      "Integer programming",
      "Graph algorithms"
    ],
    "keywords": [
      "extension complexity",
      "matching polytope",
      "mixed-integer formulations",
      "slicing"
    ],
    "aliases": "MILEF MILP lower bounds graph matchings",
    "authors": "Robert Hildebrand, Robert Weismantel and Rico Zenklusen"
  },
  "euclidean-steinitz-ip": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Integer programming",
      "Geometry"
    ],
    "keywords": [
      "Steinitz lemma",
      "Graver bases",
      "vector balancing",
      "lattice counting"
    ],
    "aliases": "zero sum sequences Euclidean norm conditional bounds"
  },
  "equivariant-perturbation-iv": {
    "topics": [
      "Cutting planes",
      "Integer programming",
      "Geometry"
    ],
    "keywords": [
      "infinite group problem",
      "equivariant perturbation",
      "triangulations",
      "extremality"
    ],
    "aliases": "Gomory Johnson group cuts two-row facets",
    "authors": "Robert Hildebrand, Matthias Köppe and Luze Xu"
  },
  "determinant-packing": {
    "authors": "Robert Hildebrand · OpenAI Codex",
    "topics": [
      "Integer programming",
      "Geometry"
    ],
    "keywords": [
      "integer hulls",
      "determinant bounds",
      "irreducible points",
      "lattice packing"
    ],
    "aliases": "subdeterminant vertex counting Delta"
  },
  "minkowski-subdivisions": {
    "topics": [
      "Geometry",
      "Cutting planes"
    ],
    "keywords": [
      "Minkowski sums",
      "polyhedral subdivisions",
      "tilings",
      "braid arrangements"
    ],
    "aliases": "cellular projections infinite group problem",
    "authors": "Robert Hildebrand"
  }
}

function keywords(words){
  const box=document.createElement('div')
  box.className='tags'
  for(const word of words){
    const button=document.createElement('button')
    button.type='button'
    button.textContent=word
    button.addEventListener('click',()=>{
      selected=0
      search.value=word
      filter()
      search.focus({preventScroll:true})
      document.querySelector('#switcher').scrollIntoView()
    })
    box.append(button)
  }
  return box
}
function describe(article){
  const info=subjects[article.id]
  if(!info)return
  const heading=article.querySelector('h2')
  article.querySelector('.topic').textContent=info.topics.slice(0,3).join(' · ')
  if(info.authors){
    const byline=document.createElement('p')
    byline.className='byline'
    byline.textContent=info.authors
    heading.after(byline)
  }
  article.querySelector('.actions').before(keywords(info.keywords))
  if(!info.companions)return
  let details=article.querySelector('details')
  if(!details){
    details=document.createElement('details')
    const label=document.createElement('summary')
    label.textContent='Related papers ('+info.companions.length+')'
    details.append(label)
    article.append(details)
  }
  for(const paper of info.companions){
    let row=article.querySelector('a[href$="'+paper.pdf+'"]')?.closest('.note')
    if(!row){
      row=document.createElement('div')
      row.className='note'
      const link=document.createElement('a')
      link.href=paper.pdf
      link.textContent=paper.title+' ↗'
      row.append(link)
      details.append(row)
    }
    row.append(keywords(paper.keywords))
  }
}
const articles = [...document.querySelectorAll('article')]
const tabs = [...document.querySelectorAll('.tabs button')]
const search = document.querySelector('input')
const normalize = s => s.normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase().replace(/[-‐‑–—]/g,' ')
// Separate adjacent fields so a title ending in 'ts' and a date starting
// with 'Posed' cannot create a spurious match for 'TSP'.
function searchableText(el){
  const walker=document.createTreeWalker(el,NodeFilter.SHOW_TEXT)
  const parts=[]
  while(walker.nextNode()) parts.push(walker.currentNode.nodeValue)
  return parts.join(' ')
}
articles.forEach(describe)
const texts = articles.map(el => normalize([searchableText(el),el.id,subjects[el.id]?.aliases,...(subjects[el.id]?.topics||[])].join(' ')))
let selected = 0
function filter() {
  const terms = normalize(search.value.trim()).split(/\s+/)
  tabs.forEach((b,i) => b.setAttribute('aria-pressed', String(selected===i)))
  let count = 0
  articles.forEach((el,i) => {
    el.hidden = (selected !== 0 && !(subjects[el.id]?.topics||[el.dataset.topic]).includes(tabs[selected].textContent)) || !terms.every(q=>texts[i].includes(q))
    if (!el.hidden) {
      count++
      const details=el.querySelector('details')
      if(details && search.value.trim() && [...details.querySelectorAll('.note')].some(note=>terms.every(t=>normalize(searchableText(note)).includes(t))))details.open=true
    }
  })
  document.querySelector('#empty').hidden = count>0
  document.querySelector('#result').textContent = selected || search.value.trim() ? count+' of '+articles.length+' entries' : ''
  byId('clearPapers').hidden=!(selected || search.value.trim())
}
function reset() { search.value=''; selected=0; filter() }
search.addEventListener('input',filter)
tabs.forEach((btn,i) => btn.addEventListener('click',()=>{selected=i;filter()}))
document.querySelector('#empty button').addEventListener('click',()=>{reset();search.focus()})
const byId = id => document.getElementById(id)
const groups = [...document.querySelectorAll('.group')]
const query = byId('query'), project = byId('project'), kind = byId('kind')
const rows = groups.map(g=>[g,[...g.querySelectorAll('.claim')].map(el=>[el,normalize(g.querySelector('h2').textContent+' '+searchableText(el))])])
function filterClaims(){
  const terms = normalize(query.value.trim()).split(/\s+/)
  let n=0
  for(const [g,entries] of rows){
    const before=n
    for(const [el,txt] of entries){
      el.hidden=!!((project.value && g.dataset.key!==project.value)||(kind.value && el.dataset.kind!==kind.value)||!terms.every(t=>txt.includes(t)))
      if(!el.hidden)n++
    }
    g.hidden=n===before
  }
  byId('hits').textContent=n===0?'No matches':n===1?'1 entry':n+' entries'
}
function clearClaims(key=''){
  query.value=kind.value=''
  project.value=key
  filterClaims()
}
for(const el of [query,project,kind])el.addEventListener('input',filterClaims)
byId('reset').onclick=()=>{clearClaims();query.focus()}
byId('clearPapers').onclick=()=>{reset();search.focus()}
const qs=byId('qsearch'), area=byId('qarea'), rating=byId('qrating')
const questions=[...document.querySelectorAll('.questions li')].map(li=>
  [li,li.querySelector('small').textContent,normalize(searchableText(li.querySelector('div')))])
function filterQuestions(){
  const q=normalize(qs.value.trim())
  const number=/^#?\d+$/.test(q) ? Number(q.replace('#','')) : null
  let n=0
  for(const [li,topic,txt] of questions){
    const match=number!==null&&number<1000 ? li.id==='question-'+number : q.split(/\s+/).every(term=>txt.includes(term))
    li.hidden=!match||!!(area.value && topic!==area.value)||!!(rating.value && li.dataset.stars!==rating.value)
    if(!li.hidden)n++
  }
  byId('qcount').textContent=n===0?'No matches':n+' of '+questions.length+' entries'
}
function clearQuestions(){
  qs.value=area.value=rating.value=''
  filterQuestions()
}
for(const f of [qs,area,rating])f.addEventListener('input',filterQuestions)
byId('qreset').onclick=()=>{clearQuestions();qs.focus()}
function deepLink(){
  const id=location.hash.slice(1)
  const target=byId(id)
  const claim=target?.matches('.claim')
  const detail=!!(claim||id==='results'||id.startsWith('results-'))
  const question=target?.matches('.questions li')
  const open=!!(question||['open-questions','questions','conjectures','open','open-problems-tab'].includes(id))
  byId('open-questions').hidden=!open
  byId('papers').hidden=detail||open
  byId('results').hidden=!detail
  document.querySelectorAll('#switcher a').forEach((a,i)=>{
    if(i===(open?2:Number(detail)))a.setAttribute('aria-current','page')
    else a.removeAttribute('aria-current')
  })
  if(open){
    if(!question || target.hidden)clearQuestions()
    ;(question?target:byId('switcher')).scrollIntoView()
  }else if(detail){
    if(!claim||target.hidden)clearClaims(id.startsWith('results-')?id.slice(8):'')
    ;(claim?target:byId('switcher')).scrollIntoView()
  }else if(target?.matches('article')){
    if(target.hidden)reset()
    const details=target.querySelector('details')
    if(details)details.open=true
    target.scrollIntoView()
  }else if(id==='robotics'){
    reset()
    target.scrollIntoView()
  }else if(id==='papers'){
    reset()
    byId('switcher').scrollIntoView()
  }
}
window.addEventListener('hashchange',deepLink)
document.querySelectorAll('a[href^="#"]').forEach(a=>a.addEventListener('click',e=>{
  if(a.hash===location.hash){e.preventDefault();deepLink()}
}))
filter()
filterClaims()
deepLink()
