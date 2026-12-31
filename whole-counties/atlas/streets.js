'use strict';
// Invert the ellipsoidal Albers projection of the atlas display paths.
// GRS80, EPSG:5070 and EPSG:3338. Keep the Aleutians unwrapped.
function albersInverse(ak){
 const [lat0,lon0,lat1,lat2]=ak?[50,-154,55,65]:[23,-96,29.5,45.5];
 const rad=Math.PI/180,a=6378137,f=1/298.257222101,e2=f*(2-f),e=Math.sqrt(e2);
 const q=s=>(1-e2)*(s/(1-e2*s*s)+Math.atanh(e*s)/e);
 const m=s=>(1-s*s)/(1-e2*s*s);
 const i=Math.sin(lat1*rad),j=Math.sin(lat2*rad);
 const n=(m(i)-m(j))/(q(j)-q(i)),c=m(i)+n*q(i);
 const y0=Math.sqrt(c-n*q(Math.sin(lat0*rad)));
 return (X,Y)=>{
  const x=X*10*n/a,y=y0+Y*10*n/a,target=(c-x*x-y*y)/n;
  let s=target/2;
  for(let t=0;t<4;t++)s-=(q(s)-target)*(1-e2*s*s)**2/(2*(1-e2));
  return [Math.asin(s)/rad,lon0+Math.atan2(x,y)/n/rad]
 };
}
let streetMap,streetOn=false,districtLayers,countyLayers,streetBounds;
function streetHome(){streetMap.fitBounds(streetBounds,{paddingTopLeft:[24,80],paddingBottomRight:[24,28]})}
function paintStreets(){
 if(!streetOn)return;
 const county=mode==='county',alpha=$('opacity').value/100;
 $('alpha').textContent=Math.round(alpha*100)+'%';
 districtLayers.forEach((p,i)=>{
  const active=!county&&selected===i;
  p.setStyle({weight:active?3:1.2,color:active?'#071b32':'#224459',opacity:active?1:.73,fillOpacity:alpha*(!county&&selected>=0&&!active?.26:1)});
  p.getElement().style.pointerEvents=county?'none':'auto'
 });
 countyLayers.forEach((p,i)=>{
  const active=county&&selected===i;
  p.setStyle({color:'#111c32',weight:active?3:1,opacity:active?1:($('lines').checked?.8:0),dashArray:active?null:'4 3',fillOpacity:active?.15:0});
  p.getElement().style.pointerEvents=county?'auto':'none'
 })
}
function createStreets(){
 const inverse=albersInverse(key.startsWith('AK'));
 streetMap=L.map('streets',{zoomControl:false,zoomSnap:.25,minZoom:2,maxZoom:19,attributionControl:true});
 const tiles=L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,
 attribution:'&copy; <a href="https://www.openstreetmap.org/copyright">OpenStreetMap contributors</a>'}).addTo(streetMap);
 tiles.on('tileerror',()=>$('tileWarning').hidden=false);
 function polygon(path,i,county){
  const rings=path.split('M').slice(1).map(r=>r.slice(0,-1).split(' ').map(pair=>{
   const [x,y]=pair.split(',');return inverse(+x,+y)
  }));
  const p=L.polygon(rings,{fillColor:county?'#fedb77':data.colors[i],fillRule:'evenodd',smoothFactor:.4,bubblingMouseEvents:false}).addTo(streetMap);
  p.on('click',()=>choose(i));
  p.on('mouseover',()=>{
   preview(items[i]);$('tip').hidden=true;
   p.setStyle({weight:3,color:'#061933',opacity:1,fillOpacity:county?.22:Math.min(.95,+$('opacity').value/100+.22)});
   p.bindTooltip($('tip').textContent.replaceAll('\n','<br>'),{sticky:true,direction:'auto'}).openTooltip()
  });
  p.on('mouseout',()=>{p.unbindTooltip();preview(null);paintStreets()});
  return p
 }
 districtLayers=data.paths.map((path,i)=>polygon(path,i,false));
 countyLayers=cs.map((v,i)=>polygon(v[2],i,true));
 streetBounds=L.featureGroup(districtLayers).getBounds();
 streetMap.on('click',()=>choose(-1));
 new ResizeObserver(()=>streetMap.invalidateSize()).observe($('streets'));
}
function enableStreets(){
 $('streetToggle').disabled=false;
 $('streetToggle').onclick=()=>{
  streetOn=!streetOn;preview(null);
  $('streetToggle').setAttribute('aria-pressed',streetOn);
  $('streetToggle').textContent=streetOn?'Plain map':'Streets';
  $('streets').hidden=$('fade').hidden=!streetOn;
  $('tileWarning').hidden=true;
  svg.style.display=streetOn?'none':'block';$('hint').hidden=streetOn;
  if(streetOn){
   if(!streetMap){createStreets();streetHome()}
   else streetMap.invalidateSize();
   paintStreets()
  }
 };
 $('opacity').oninput=paintStreets
}
