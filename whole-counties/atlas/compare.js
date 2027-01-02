'use strict';
const $=id=>document.getElementById(id), maps=[...document.querySelectorAll('svg')];
const key=new URLSearchParams(location.search).get('plan')||'MD_CD';
const fmt=n=>n.toLocaleString('en-US'), signed=n=>n>0?'+'+n:String(n);
const plural=(x,s)=>fmt(x)+' '+s+(x===1?'':'s');
const palette={less:'#08736c',more:'#ad460e',redrawn:'#735399',same:'#849ba6'};
const tint={less:'#92d7c8',more:'#f2b280',redrawn:'#c5b3e0',same:'#cad9df'};
let cs,plans,rows,base,box,selected=null,mode='splits';
async function load(url){
 const r=await fetch(url);
 if(!r.ok)throw Error('Missing '+url);
 if(url.split('?')[0].endsWith('.json'))return r.json();
 return new Response(r.body.pipeThrough(new DecompressionStream('gzip'))).json();
}
function view(b){
 box=b;
 for(const m of maps)m.setAttribute('viewBox',b.join(' '));
}
function fit(rect,margin){
 const {x,y,width:w,height:h}=rect;
 view([x-margin*w,y-margin*h,w*(1+2*margin),h*(1+2*margin)]);
}
function zoom(f,p){
 if(!box)return;
 const [x,y,w,h]=box;
 f=Math.max(base[2]/350/w,Math.min(base[2]*1.25/w,f));
 const [a,b]=p||[x+w/2,y+h/2];
 view([a+(x-a)*f,b+(y-b)*f,w*f,h*f]);
}
function pick(i,move=false){
 const r=rows[i];
 for(const m of maps)m.querySelector('.focus').setAttribute('d',r?cs[i][2]:'');
 for(const k of ['a','b']){
  const el=$(k+'County');
  el.textContent=r?r.name+' · '+plural(r[k],'split'):'';
  el.title=r?'Districts: '+r.districts[k==='a'?0:1]:'';
 }
 $('peek').textContent=r?r.name+'  ·  A: '+plural(r.a,'split')+'  →  B: '+plural(r.b,'split')+'  ·  '+r.note+'  ·  '+fmt(r.pop)+' residents':'Hover over a county or select it to zoom in.';
 if(move&&r){
  selected=i;
  fit(maps[0].querySelector('[data-i="'+i+'"]').getBBox(),.23);
  document.querySelectorAll('tbody tr').forEach(tr=>tr.classList.toggle('active',+tr.dataset.i===i));
  if(maps[0].getBoundingClientRect().top<0)$('panes').scrollIntoView({block:'center'});
 }
}
function events(m){
 let drag;
 const point=e=>new DOMPoint(e.clientX,e.clientY).matrixTransform(m.getScreenCTM().inverse());
 m.onwheel=e=>{e.preventDefault();const p=point(e);zoom(Math.exp(Math.sign(e.deltaY)*.19),[p.x,p.y])};
 m.onpointerdown=e=>{
  if(!e.isPrimary)return;
  drag={x:e.clientX,y:e.clientY,i:e.target.dataset.i,start:box,scale:m.getScreenCTM().a};
  m.setPointerCapture(e.pointerId);
 };
 m.onpointermove=e=>{
  if(!e.isPrimary)return;
  if(!drag){if(e.target.dataset.i!==undefined)pick(+e.target.dataset.i);else pick(selected);return}
  const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
  if(Math.hypot(dx,dy)>4)drag.moved=true;
  if(drag.moved){
   const [x,y,w,h]=drag.start;
   view([x-dx/drag.scale,y-dy/drag.scale,w,h]);
  }
 };
 m.onpointerup=e=>{
  if(!e.isPrimary||!drag)return;
  if(!drag.moved&&drag.i!==undefined)pick(+drag.i,true);
  drag=null;
 };
 m.onpointercancel=()=>drag=null;
 m.onpointerleave=()=>{if(!drag)pick(selected)};
}
function paint(){
 maps.forEach((m,j)=>{
  const districts=plans[j].paths.map((p,i)=>'<path class="district" d="'+p+'" fill="'+(mode==='districts'?plans[j].colors[i]:'none')+'" stroke="'+(mode==='districts'?'white':'#38526a')+'" stroke-width=".85"/>').join('');
  const fills=[],edges=[];
  for(const r of rows){
   const p=cs[r.i][2],count=j?r.b:r.a;
   fills.push('<path d="'+p+'" fill="'+(count?tint[r.type]:'#edf1f1')+'"/>');
   const mark='<path d="'+p+'" data-i="'+r.i+'" fill="transparent" stroke="'+palette[r.type]+'" stroke-width="'+(r.type==='same'?.65:2.3)+'"/>';
   if(r.type==='same')edges.unshift(mark);else edges.push(mark);
  }
  m.innerHTML='<g class="counties">'+(mode==='splits'?fills.join(''):'')+'</g>'+districts+edges.join('')+'<path class="focus" stroke="#102a43" stroke-width="3" fill="#fff" fill-opacity=".16"/>';
 });
 $('how').textContent=plans[0].identical?(mode==='splits'?'Shaded counties are divided. Thin dark lines mark district boundaries.':'Colors distinguish neighboring districts.'):(mode==='splits'?'Shading marks divided counties. Thin dark lines show district boundaries. ':'Colors distinguish neighboring districts within each map. Colors and district numbers are local to each plan. ')+'Colored outlines show changes from A to B. Drag or zoom either map to move both.';
 pick(selected);
}
function table(){
 const f=$('filter').value,q=$('find').value.toLowerCase().trim();
 const visible=rows.filter(r=>(!q||r.name.toLowerCase().includes(q)||r.id.includes(q))&&(f==='all'||f===r.type||(f==='changed'&&r.type!=='same')))
 .sort((a,b)=>Math.abs(b.diff)-Math.abs(a.diff)||a.name.localeCompare(b.name));
 $('empty').hidden=visible.length>0;
 $('rows').replaceChildren();
 for(const r of visible){
  const tr=document.createElement('tr');tr.dataset.i=r.i;
  tr.classList.toggle('active',r.i===selected);
  tr.innerHTML='<td><button></button></td><td>'+r.a+'</td><td>'+r.b+'</td><td class="'+r.type+'"><b>'+signed(r.diff)+'</b></td><td>'+r.note+'</td>';
  tr.querySelector('button').textContent=r.name;
  tr.onpointerenter=()=>pick(r.i);tr.onpointerleave=()=>pick(selected);tr.onclick=()=>pick(r.i,true);
  $('rows').append(tr);
 }
}
function download(){
 const csv=[['case','county_fips','county','population','splits_A','splits_B','change_B_minus_A','internal_change','districts_A','districts_B'],...rows.map(r=>[key,r.id,r.name,r.pop,r.a,r.b,r.diff,r.note,...r.districts])];
 const link=document.createElement('a');
 link.href=URL.createObjectURL(new Blob([csv.map(row=>row.map(v=>'"'+String(v).replaceAll('"','""')+'"').join(',')).join('\r\n')],{type:'text/csv'}));
 link.download=key+'-comparison.csv';link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1500);
}
async function init(){
 const catalog=await load('catalog.json?v=8');
 if(!Object.hasOwn(catalog,key))throw Error('Unknown plan');
 const info=catalog[key];
 for(const [id,t] of Object.entries(catalog).sort((a,b)=>a[1].state.localeCompare(b[1].state)))$('plan').add(new Option(t.state+' · '+t.chamber+(t.identical?' · Identical maps':+t.upper>+t.unrestricted?'  (+'+plural(t.upper-t.unrestricted,'split')+')':' · Different maps, same split total'),id));
 $('plan').value=key;$('plan').onchange=()=>location.search='?plan='+$('plan').value;
 $('single').href='map.html?plan='+key;
 document.title=info.state+' · '+info.chamber+' | Compare plans';
 $('title').textContent=info.state;
 $('ch').textContent=info.chamber.toUpperCase()+'   /   '+info.k+' DISTRICTS';
 $('limits').textContent='Allowed population per district: '+fmt(+info.L)+' to '+fmt(+info.U)+'.';
 const [a,b,c]=await Promise.all([load('baseline/'+key+'.bin'),load('vectors/'+key+'.bin'),load('vectors/'+key.slice(0,2)+'.bin')]);
 plans=[a,b];cs=c;
 rows=cs.map(([id,name],i)=>{
  const [left,right,changed]=a.changes[i],diff=right-left;
  const type=diff<0?'less':diff>0?'more':changed?'redrawn':'same';
  const note=diff<0?(right?'Fewer splits':'Became whole'):diff>0?(left?'More splits':'Newly divided'):changed?'Redrawn, same count':'Same internal boundaries';
  const parts=plans.map(p=>p.pieces.filter(v=>v[0]===id));
  if(parts[0].length!==left+1||parts[1].length!==right+1)throw Error('County data mismatch');
  return {i,id,name,a:left,b:right,diff,type,note,pop:parts[0].reduce((s,t)=>s+t[2],0),districts:parts.map(p=>p.map(t=>t[1]).join(' '))};
 });
 const splits=k=>rows.reduce((s,r)=>s+r[k],0),whole=k=>rows.filter(r=>!r[k]).length;
 if(splits('a')!==+info.unrestricted||splits('b')!==+info.upper||whole('b')!==+info.whole)throw Error('Totals mismatch');
 for(const k of ['a','b'])$(k).innerHTML='<span><strong>'+whole(k)+'</strong> of '+rows.length+' whole </span><span><em> · </em><strong>'+splits(k)+'</strong> splits</span>';
 const dw=whole('b')-whole('a'),ds=splits('b')-splits('a');
 $('net').innerHTML='<span>A → B</span><span><strong>'+signed(dw)+'</strong> whole '+(dw===1?'county':'counties')+'</span><span><strong>'+signed(ds)+'</strong> '+(ds===1?'split':'splits')+'</span>';
 const count=t=>rows.filter(r=>r.type===t).length;
 $('summary').textContent=count('less')+' with fewer splits · '+count('more')+' with more · '+count('redrawn')+' redrawn at the same count · '+count('same')+' unchanged';
 if(count('same')===rows.length){
  $('filter').value='all';
  if(a.identical){
   $('net').textContent='Same boundaries · Same split count';
   $('reason').textContent='All '+fmt(+info.blocks)+' Census blocks are assigned to the same districts. Both objectives are met by this map.';
   $('samePlan').hidden=false;
   document.querySelector('.legend').hidden=true;
   $('tableTitle').textContent='County splits';
   $('summary').textContent='All '+rows.length+' counties have the same splits in both plans.';
   $('filter').hidden=true;
   function layout(two){
    $('panes').classList.toggle('shared',!two);
    $('both').textContent=two?'Show one map':'Show side by side';
    $('both').setAttribute('aria-expanded',String(two));
    const top=maps[0].parentElement.querySelector('.top');
    top.querySelector('b').textContent=two?'A':'A = B';
    top.querySelector('h2').textContent=two?'Minimize splits':'One map for both objectives';
   }
   layout(false);
   $('both').onclick=()=>layout($('panes').classList.contains('shared'));
  }
 }
 if(!a.identical&&ds===0)$('net').insertAdjacentHTML('beforeend','<b>Different maps, same split total</b>');
 paint();table();fit(maps[0].querySelector('.counties').getBBox(),.044);base=box;
 maps.forEach(events);
 $('reset').onclick=()=>{view(base);selected=null;pick(null);table()};
 $('plus').onclick=()=>zoom(.68);$('minus').onclick=()=>zoom(1.47);
 $('filter').onchange=table;$('find').oninput=()=>{if($('find').value)$('filter').value='all';table()};
 $('csv').onclick=download;
 for(const el of document.querySelectorAll('[data-mode]'))el.onclick=()=>{
  mode=el.dataset.mode;paint();
  for(const item of document.querySelectorAll('[data-mode]'))item.setAttribute('aria-pressed',String(el===item));
 };
}
init().catch(e=>{$('net').textContent='';$('err').hidden=false;$('err').textContent='Could not display the comparison. '+e.message});
