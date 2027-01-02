'use strict';
const $=id=>document.getElementById(id),svg=$('map'),fmt=n=>Number(n).toLocaleString('en-US'),plan=$('plan');
const fail=e=>{$('fatal').textContent='Could not load this file. Try the state ZIP or map image. '+e.message;$('fatal').hidden=false};
const read=async url=>{const r=await fetch(url);if(!r.ok)throw Error(url);return r};
const unpack=async k=>new Response((await read('vectors/'+k+'.bin')).body.pipeThrough(new DecompressionStream('gzip'))).json();
const key=new URLSearchParams(location.search).get('plan')||'FL_CD';
let data,info,cs,names,mode='district',items=[],box,base,selected=-1;
const label=i=>mode==='district'?'District '+(i+1):cs[i][1];
const view=b=>{box=b;svg.setAttribute('viewBox',b.join(' '))};
function fit(rect,pad){const {x,y,width:w,height:h}=rect;view([x-w*pad,y-h*pad,w*(1+2*pad),h*(1+2*pad)])}
function point(e){return new DOMPoint(e.clientX,e.clientY).matrixTransform(svg.getScreenCTM().inverse())}
function zoom(f,p){const [x,y,w,h]=box;f=Math.max(base[2]/200/w,Math.min(base[2]*1.25/w,f));p=p||{x:x+w/2,y:y+h/2};view([p.x+(x-p.x)*f,p.y+(y-p.y)*f,w*f,h*f])}
let metrics,hovered=null;
const measures=['Polsby–Popper','Reock','Convex hull ratio'];
const pct=v=>(v>0?'+':'')+Number(v).toFixed(3)+'%';
function preview(el){
 if(el===hovered)return;
 hovered=el;
 $('hover').setAttribute('d',el?el.getAttribute('d'):'');
 $('tip').hidden=!el;
 if(!el)return;
 const i=+el.dataset.i,d=data.stats[i],p=data.pieces.filter(a=>a[0]===cs[i]?.[0]);
 $('tip').textContent=label(i)+'\n'+(mode==='district'?fmt(d.population)+' people · '+pct(+d.deviation_pct)+' from ideal\nPolsby–Popper '+metrics[i][2].toFixed(3):
 fmt(p.reduce((s,a)=>s+a[2],0))+' people · '+(p.length===1?'Whole county':p.length+' districts · '+(p.length-1)+' split'+(p.length>2?'s':'')));
}
function countyExamples(){
 const counts=new Map(cs.map(([id])=>[id,0]));
 for(const [id] of data.pieces)counts.set(id,counts.get(id)+1);
 const n=cs.map(([id])=>counts.get(id));
 for(const d of new Set([1,Math.max(...n)])){
  const i=n.indexOf(d);
  if(i<0)continue;
  const b=document.createElement('button');
  b.className='item';
  b.textContent='Show '+cs[i][1]+' · '+(d===1?'1 district, 0 splits':d+' districts, '+(d-1)+(d===2?' split':' splits'));
  b.onclick=()=>{switchMode('county',i);$('zoom').click();$('pick').scrollIntoView({block:'nearest'})};
  $('examples').append(b);
 }
}
function statistics(){
 const rows=measures.map((label,j)=>{
   const a=metrics.map(d=>d[j+2]);
   return '<tr><td>'+label+'</td>'+[a.reduce((s,x)=>s+x,0)/a.length,Math.min(...a),Math.max(...a)].map(v=>'<td>'+v.toFixed(3)+'</td>').join('')+'</tr>'
 }).join('');
 const tile=(value,label)=>'<span><b>'+value+'</b>'+label+'</span>';
 const range=100*(info.max_population-info.min_population)/info.ideal;
 $('metrics').innerHTML='<div class="stats">'+tile(fmt(Math.round(+info.ideal)),'Ideal population ≈')+tile(Number(info.max_abs_pct).toFixed(3)+'%','Max. absolute deviation')+tile(range.toFixed(3)+'%','Total deviation')+tile(info.divided,'Divided counties')+'</div>'+
 '<div class="kicker">Compactness</div><table><thead><tr><th>Measure</th><th>Mean</th><th>Min</th><th>Max</th></tr></thead><tbody>'+rows+'</tbody></table>'+
 '<details><summary>Plan details &amp; methods</summary><p>'+fmt(info.population)+' people · '+fmt(info.blocks)+' blocks<br>'+info.single_county_districts+' districts within one county<br>Up to '+info.max_districts_per_county+' districts per county<br>'+fmt(info.people_in_divided_counties)+' people in divided counties</p>'+
 '<small>A county touching three districts counts as two splits. Total deviation is the largest population minus the smallest, divided by the ideal. The ideal is state population divided by district count.</small>'+
 '<small>Scores approach 1 for more compact shapes. Polsby–Popper is 4π × area / perimeter². Reock divides area by the area of the smallest enclosing circle. The hull ratio divides it by the area of the convex hull. Means weight each district equally.</small>'+
 '<small>Scores use unsimplified 2020 TIGER boundaries including water, projected in Albers equal area (EPSG 5070, Alaska 3338). Coastlines, islands and holes affect perimeter. Display outlines are simplified.</small><a href="compactness.csv">District scores CSV</a></details>'
}
function choose(i){
 preview(null);
 selected=i;paintStreets();$('pick').value=i;
 $('focus').setAttribute('d',i<0?'':items[i].getAttribute('d'));
 for(const el of $('districts').children)el.classList.toggle('muted',i>=0&&mode==='district'&&el!==items[i]);
 if(i<0){$('info').innerHTML='<p>Select a '+mode+' to inspect its population and county splits.</p><small>White borders separate districts. Colors repeat. Dark lines mark counties. Water blocks are included.</small>';return}
 const isD=mode==='district',p=data.pieces.filter(a=>isD?a[1]===i+1:a[0]===cs[i][0]).sort((a,b)=>b[2]-a[2]);
 const total=p.reduce((s,r)=>s+r[2],0),blocks=p.reduce((s,r)=>s+r[3],0),d=data.stats[i];
 const sub=isD?pct(+d.deviation_pct)+' from ideal · '+d.divided_counties+(d.divided_counties==='1'?' divided county':' divided counties'):(p.length-1)+(p.length===2?' split':' splits')+' · FIPS '+cs[i][0];
 $('info').innerHTML='<h2>'+label(i)+'</h2><div class="stats"><span><b>'+fmt(total)+'</b>Population</span><span><b>'+fmt(blocks)+'</b>Blocks</span></div><p>'+sub+'</p><button id="zoom">Zoom to selection</button><hr><strong>'+(isD?'County':'District')+' intersections · population</strong>';
 if(isD){
  const a=metrics[i];
  $('zoom').insertAdjacentHTML('beforebegin','<dl>'+['Area incl. water','Perimeter',...measures].map((name,j)=>'<dt>'+name+'</dt><dd>'+(j<2?fmt(+a[j].toFixed(1))+(j?' km':' km²'):a[j].toFixed(3))+'</dd>').join('')+'</dl>')
 }
 $('zoom').onclick=()=>streetOn?streetMap.fitBounds((isD?districtLayers:countyLayers)[i].getBounds(),{padding:[55,75]}):fit(items[i].getBBox(),.16);
 for(const [c,j,pop] of p){
  const b=document.createElement('button');b.className='item';b.innerHTML='<span>'+(isD?names[c]:'District '+j)+'</span><b>'+fmt(pop)+'</b>';
  b.onclick=()=>{switchMode(isD?'county':'district',isD?cs.findIndex(a=>a[0]===c):j-1);$('pick').scrollIntoView({block:'nearest'})};
  $('info').append(b)
 }
}
function switchMode(m,i=-1){
 mode=m;$('mode').value=m;const county=m==='county';
 $('counties').style.pointerEvents=county?'all':'none';
 $('counties').style.display=county||$('lines').checked?'':'none';
 $('lines').disabled=county;if(county)$('lines').checked=true;
 items=Array.from($(county?'counties':'districts').children);
 $('pick').replaceChildren(new Option('',-1));
 $('pick').options[0].text=county?'All counties':'All districts';
 const order=items.map((_,j)=>j);if(county)order.sort((a,b)=>label(a).localeCompare(label(b)));
 for(const j of order)$('pick').add(new Option(label(j),j));
 choose(i)
}
function layer(id,paths){
 paths.forEach((d,i)=>{
  const path=document.createElementNS(svg.namespaceURI,'path');path.setAttribute('d',d);
  const county=id==='counties';
  path.setAttribute('fill',county?'transparent':data.colors[i]);path.setAttribute('fill-rule','evenodd');
  path.setAttribute('stroke',county?'#102c40':'white');path.setAttribute('stroke-width',county?'.65':'1.1');
  path.setAttribute('stroke-opacity',county?'.65':'1');path.dataset.i=i;$(id).append(path)
 })
}
async function download(){
 const btn=$('csv');btn.disabled=true;btn.textContent='Checking blocks…';
 try{
  const buf=await (await read($('zip').href)).arrayBuffer(),z=new DataView(buf);
  if(z.getUint32(0,true)!==0x04034b50||z.getUint16(8,true)!==8)throw Error('Unexpected archive format');
  const start=30+z.getUint16(26,true)+z.getUint16(28,true),len=z.getUint32(18,true);
  const stream=new Blob([buf.slice(start,start+len)]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
  const text=await new Response(stream).text(),header=text.slice(0,text.indexOf('\n')).trim().split(','),idx=header.indexOf(key);
  let n=0,pos=text.indexOf('\n')+1,chunk='GEOID,DISTRICT\r\n';const parts=[],labels=new DataView(new ArrayBuffer(+info.blocks*2));
  while(pos<text.length){
   const end=text.indexOf('\n',pos);if(end===-1)throw Error('Incomplete CSV');
   const a=text.slice(pos,end).split(','),j=+a[idx];pos=end+1;
   if(!/^\d{15}$/.test(a[0])||!Number.isInteger(j)||j<1||j>+info.k)throw Error('Unexpected CSV');
   labels.setUint16(n++*2,j-1,true);chunk+=a[0]+','+j+'\r\n';
   if(n%10000===0){parts.push(chunk);chunk=''}
  }
  const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',labels.buffer)),x=>x.toString(16).padStart(2,'0')).join('');
  if(n!==+info.blocks||hash!==info.sha256)throw Error('Label mismatch');
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([...parts,chunk],{type:'text/csv'}));a.download=key+'-blocks.csv';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),30000);
  $('dra').open=true;btn.textContent='Download again'
 }catch(e){btn.textContent='Download DRA CSV';fail(e)}finally{btn.disabled=false}
}
async function init(){
 const catalog=await (await read('catalog.json?v=8')).json();
 if(!Object.hasOwn(catalog,key))throw Error('Unknown case');
 info=catalog[key];
 if(info.identical)$('compare').textContent='Compare plans · Identical maps';
 $('compare').href='compare.html?plan='+key;
 for(const [k,v] of Object.entries(catalog).sort((a,b)=>a[1].state.localeCompare(b[1].state)))plan.add(new Option(v.state+' · '+v.chamber,k));
 plan.value=key;plan.onchange=()=>location.search='?plan='+plan.value;
 $('zip').href='assignments/'+key.slice(0,2)+'.zip';$('png').href='maps/'+key+'.png';
 $('title').textContent=info.state;$('ch').textContent=info.chamber+' · '+info.k+' districts';document.title=info.state+' · '+info.chamber+' | County splits';
 $('summary').innerHTML='<p>'+info.whole+' of '+info.counties+' counties whole<br><strong>'+info.upper+' splits</strong> · '+(+info.gap?'Optimum '+info.lower+'–'+info.upper:'Checked optimum')+'</p><small>District population range<br>'+fmt(info.min_population)+' to '+fmt(info.max_population)+'<br>Allowed '+fmt(info.L)+' to '+fmt(info.U)+'</small>';
 const evidence={
  integer:'The split lower bound can be checked by integer enumeration or a saved proof tree without an optimizer.',
 };
 const finalChecks={
  CA_SS:'Six choices failed the fragment test. A connected component search excluded the other two choices at 25 splits across 22 contact patterns.',
  IL_SH:'Removing incompatible rows reduced the model from 37,172 to 25,929 variables. A checked proof tree excluded 88 splits.',
  MO_SH:'All four possible sets of divided counties failed the fragment test at 116 splits.',
  NC_CD:'Mecklenburg and Wake must both be divided. With only two splits they would need separate pairs of districts. A search found no way to cover the state with these groups and the remaining districts.',
  NC_SH:'The audit ruled out 79 splits on all 56 choices of divided counties. Filtering incompatible rows resolved the last two.'
 };
 const proofInfo=info.proofs?'<p>For this plan the new checker verifies '+fmt(info.proofs)+' proof '+(info.proofs===1?'tree':'trees')+' with '+fmt(info.leaves)+' '+(info.leaves===1?'leaf':'leaves')+' in total. <a href="../cert/portable.csv">Proof records</a></p>':'';
 const detail=finalChecks[key]?'<p>'+finalChecks[key]+'</p><a href="../main.pdf#page='+(key==='NC_CD'?32:key==='CA_SS'?39:23)+'">Read the argument</a><br>':'';
 if(evidence[info.evidence])$('summary').insertAdjacentHTML('beforeend','<details><summary>How was this result checked?</summary><p>The block assignment passed the connectivity and population checks. An independent search verified the maximum number of whole counties.</p><p>'+evidence[info.evidence]+'</p>'+proofInfo+detail+'<a href="../cert/proofs.zip">Replay kit</a> · <a href="https://github.com/RobertHildebrand/AI-papers/tree/main/whole-counties/cert">Audit guide</a> · <a href="../cert/status.csv">All cases CSV</a></details>');
 $('csv').disabled=false;$('csv').onclick=download;
 [data,cs]=await Promise.all([unpack(key),unpack(key.slice(0,2))]);names=Object.fromEntries(cs.map(a=>a.slice(0,2)));
 metrics=(await (await read('vectors/'+key.slice(0,2)+'.metrics.json')).json())[key];
 statistics();
 layer('districts',data.paths);layer('counties',cs.map(a=>a[2]));
 fit($('districts').getBBox(),.095);base=box;switchMode('district');
 $('mode').onchange=e=>switchMode(e.target.value);$('lines').onchange=()=>switchMode(mode,selected);$('pick').onchange=e=>choose(+e.target.value);
 enableStreets();
 countyExamples();
 $('plus').onclick=()=>streetOn?streetMap.zoomIn():zoom(.65);
 $('minus').onclick=()=>streetOn?streetMap.zoomOut():zoom(1/.65);
 $('reset').onclick=()=>{if(streetOn)streetHome();else view(base);choose(-1)};
 svg.onwheel=e=>{e.preventDefault();zoom(Math.exp(Math.max(-.5,Math.min(.5,e.deltaY*.002))),point(e))};
 let drag=null;
 svg.onpointerdown=e=>{if(!e.isPrimary)return;drag={start:point(e),x:e.clientX,y:e.clientY,id:e.target.dataset.i};svg.setPointerCapture(e.pointerId);preview(null)};
 svg.onpointermove=e=>{
  if(drag&&e.isPrimary){const p=point(e);view([box[0]+drag.start.x-p.x,box[1]+drag.start.y-p.y,box[2],box[3]]);return}
  const tip=$('tip');preview(e.pointerType!=='touch'&&items[+e.target.dataset.i]===e.target?e.target:null);
  if(!tip.hidden){const r=svg.getBoundingClientRect();tip.style.left=Math.max(0,Math.min(r.width-tip.offsetWidth,e.clientX-r.left+10))+'px';tip.style.top=Math.max(0,Math.min(r.height-tip.offsetHeight,e.clientY-r.top>tip.offsetHeight+12?e.clientY-r.top-tip.offsetHeight-10:e.clientY-r.top+12))+'px'}
 };
 svg.onpointerleave=()=>preview(null);
 svg.onpointerup=e=>{if(!drag||!e.isPrimary)return;if(Math.hypot(e.clientX-drag.x,e.clientY-drag.y)<5)choose(drag.id===undefined?-1:+drag.id);drag=null};
 svg.onpointercancel=()=>drag=null;
}
init().catch(fail);
