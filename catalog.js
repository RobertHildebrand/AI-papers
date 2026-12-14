const articles = [...document.querySelectorAll('article')]
const tabs = [...document.querySelectorAll('.tabs button')]
const search = document.querySelector('input')
const normalize = s => s.normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase()
const texts = articles.map(el => normalize(el.textContent + ' ' + el.id))
let selected = 0
function filter() {
  const terms = normalize(search.value.trim()).split(/\s+/)
  tabs.forEach((b,i) => b.setAttribute('aria-pressed', String(selected===i)))
  let count = 0
  articles.forEach((el,i) => {
    el.hidden = (selected !== 0 && el.dataset.topic !== tabs[selected].textContent) || !terms.every(q=>texts[i].includes(q))
    if (!el.hidden) count++
  })
  document.querySelector('#empty').hidden = count>0
  document.querySelector('#result').textContent = selected || search.value.trim() ? count+' of '+articles.length+' entries' : ''
}
function reset() { search.value=''; selected=0; filter() }
search.addEventListener('input',filter)
tabs.forEach((btn,i) => btn.addEventListener('click',()=>{selected=i;filter()}))
document.querySelector('#empty button').addEventListener('click',()=>{reset();search.focus()})
const byId = id => document.getElementById(id)
const groups = [...document.querySelectorAll('.group')]
const query = byId('query'), project = byId('project'), kind = byId('kind')
const rows = groups.map(g=>[g,[...g.querySelectorAll('.claim')].map(el=>[el,normalize(g.querySelector('h2').textContent+' '+el.textContent)])])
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
function deepLink(){
  const id=location.hash.slice(1)
  const target=byId(id)
  const claim=target?.matches('.claim')
  const detail=!!(claim||id==='results'||id.startsWith('results-'))
  byId('papers').hidden=detail
  byId('results').hidden=!detail
  document.querySelectorAll('#switcher a').forEach((a,i)=>{
    if(i===Number(detail))a.setAttribute('aria-current','page')
    else a.removeAttribute('aria-current')
  })
  if(detail){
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
