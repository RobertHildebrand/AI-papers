// From the repository root after a fresh TeX build, run
// node _catalog/series.mjs graphic-tsp/main.pdf
// This series uses pdfTeX page streams with at least 20 pt of empty top margin.
// Check the margins before adding a new manuscript to the manifest.
import fs from 'node:fs'
import {inflateSync} from 'node:zlib'
const inflate=s=>inflateSync(Buffer.from(s,'latin1')).toString('latin1')
const manifest=JSON.parse(fs.readFileSync(new URL('./series.json',import.meta.url),'utf8'))
function series(item,f,inflate) {
  // Read the pdfTeX page tree without flattening annotations or converting text.
  const prev=Number(f.match(/startxref\s+(\d+)\s+%%EOF\s*$/)[1])
  const header=f.slice(prev).split('stream')[0]
  if(!header.includes('/XRef')||header.includes('/Prev')||header.includes('/Encrypt')||f.includes('/ByteRange'))throw Error('Expected an unsigned original with an xref stream')
  const objects={}, pages=[]
  for(const m of f.matchAll(/(\d+) 0 obj\s*<<\s*\/Type\s*\/ObjStm\b([\s\S]{1,270}?)stream\r?\n/g)){
    const start=m.index+m[0].length,n=+m[2].match(/\/Length\s*(\d+)/)[1],first=+m[2].match(/\/First\s*(\d+)/)[1]
    const data=inflate(f.slice(start,start+n)),offsets=data.slice(0,first).trim().split(/\s+/).map(Number)
    for(let i=0;i<offsets.length;i+=2)
      objects[offsets[i]]=data.slice(first+offsets[i+1],first+(offsets[i+3]??data.length)).trim()
  }
  const root=+header.match(/\/Root\s+(\d+)/)[1]
  function tree(id){
    const obj=objects[id]
    if(/\/Type\s*\/Page\b/.test(obj)){pages.push(id);return}
    for(const ref of obj.match(/\/Kids\s*\[([^\]]*)\]/)[1].matchAll(/(\d+) 0 R/g))tree(+ref[1])
  }
  tree(+objects[root].match(/\/Pages\s*(\d+)/)[1])
  if(!pages.length)throw Error('Missing pages')
  let next=+header.match(/\/Size\s*(\d+)/)[1]
  const changes={}
  function add(obj){changes[next]=obj;return next++}
  const regular=add('<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>')
  const bold=add('<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>')
  const literal=s=>'('+s.replace(/([\\()])/g,'\\$1')+')'
  const words=item.keywords.join(', '),cap=item.topic.toUpperCase()
  if(/[^\x20-\x7e]/.test(cap+words))throw Error('Use ASCII labels with these base fonts')
  const infoId=+header.match(/\/Info\s*(\d+)/)[1]
  let info=objects[infoId]||f.split('\n'+infoId+' 0 obj')[1]?.split('endobj')[0].trim()
  if(!info?.endsWith('>>'))throw Error('Missing metadata')
  const kw=literal([item.topic,...item.keywords].join('; '))
  if(/\/Keywords\s*\(\)/.test(info))info=info.replace(/\/Keywords\s*\(\)/,'/Keywords '+kw)
  else if(!info.includes('/Keywords'))info=info.slice(0,-2)+' /Keywords '+kw+' >>'
  changes[infoId]=info
  for(const [i,id] of pages.entries()){
    const obj=objects[id]
    let parent=obj,box
    for(let j=0;j<6;j++){
      box=parent.match(/\/MediaBox\s*\[0 0 ([\d.]+) ([\d.]+)\]/)
      if(box)break
      parent=objects[+parent.match(/\/Parent\s*(\d+)/)[1]]
    }
    if(!box||/\/(?:CropBox|Rotate)/.test(obj)) throw Error('Unexpected page box')
    const w=+box[1],h=+box[2],res=+obj.match(/\/Resources\s*(\d+) 0 R/)[1]
    const resources=objects[res]
    if(!/\/Font\s*<</.test(resources))throw Error('Unsupported font dictionary')
    changes[res]=resources.replace(/\/Font\s*<</,'/Font << /AiPaperSans '+regular+' 0 R /AiPaperBold '+bold+' 0 R ')
    const count=(i+1)+' / '+pages.length
    const width=s=>[...s].reduce((a,c)=>a+('ijl .,:;tfrI'.includes(c)?0.34:'mMwW'.includes(c)?0.94:'ABCDEFGHIJKLMNOPQRSTUVWXYZ'.includes(c)?0.78:0.59),0)
    const x=102+Math.ceil(width(cap)*7.35)
    const size=Math.min(8.3,Math.floor(10*(w-x-66)/width(words))/10)
    if(size<7)throw Error('Shorten the keywords')
    // Draw only in the 19.5 pt top margin. Restore the graphics state before the text.
    const stream=[
      'q','1 0 0 1 0 '+(h-19.5).toFixed(3)+' cm',
      '0.945 0.962 0.999 rg 0 0 '+w+' 19.5 re f',
      '0.115 0.277 0.727 rg 0 0 78 19.5 re f',
      '1 g BT /AiPaperBold 8 Tf 0.7 Tc 14 6.7 Td (AI PAPERS) Tj ET',
      '0.11 0.22 0.46 rg BT /AiPaperBold 7.35 Tf 0 Tc 88 6.9 Td '+literal(cap)+' Tj ET',
      '0.56 0.67 0.87 rg '+(x-7)+' 5.3 0.65 9 re f',
      '0.18 0.27 0.43 rg BT /AiPaperSans '+size+' Tf '+x+' 6.8 Td '+literal(words)+' Tj ET',
      '0.15 0.28 0.55 rg BT /AiPaperBold 8 Tf '+(w-48)+' 6.8 Td '+literal(count)+' Tj ET','Q',''
    ].join('\n')
    const streamId=add('<< /Length '+stream.length+' >>\nstream\n'+stream+'endstream')
    const contents=/\/Contents\s*(?:\[\s*(\d+ 0 R)\s*\]|(\d+ 0 R))/
    const original=obj.match(contents)
    if(!original)throw Error('Unsupported page contents')
    changes[id]=obj.replace(contents,'/Contents ['+streamId+' 0 R '+(original[1]||original[2])+']')
  }
  // Append an incremental revision so the original file remains intact.
  let out=f+'\n'
  const offsets={},ids=Object.keys(changes).map(Number).sort((a,b)=>a-b)
  for(const id of ids){offsets[id]=out.length;out+=id+' 0 obj\n'+changes[id]+'\nendobj\n'}
  const pointer=out.length
  out+='xref\n'
  for(let i=0;i<ids.length;){
    let j=i+1
    while(j<ids.length&&ids[j]===ids[j-1]+1)j++
    out+=ids[i]+' '+(j-i)+'\n'
    while(i<j)out+=String(offsets[ids[i++]]).padStart(10,'0')+' 00000 n \n'
  }
  const docId=header.match(/\/ID\s*\[[^\]]+\]/)?.[0]||''
  out+='trailer\n<< /Size '+next+' /Prev '+prev+' /Root '+root+' 0 R /Info '+infoId+' 0 R '+docId+' >>\nstartxref\n'+pointer+'\n%%EOF\n'
  const parts=out.slice(+out.match(/startxref\n(\d+)\n%%EOF\n$/)[1]).split('\n')
  let i=1
  if(parts[0]!=='xref')throw Error('Invalid trailer')
  while(parts[i]!=='trailer'){
    const [start,n]=parts[i++].split(' ').map(Number)
    for(let k=0;k<n;k++){
      const off=Number(parts[i++].slice(0,10))
      if(!out.startsWith((start+k)+' 0 obj\n'+changes[start+k]+'\nendobj',off))throw Error('Invalid offset')
    }
  }
  for(const id of pages){
    const body=changes[id],m=body.match(/\/Contents \[(\d+) 0 R (\d+) 0 R\]/)
    const s=changes[m[1]],stream=s.split('stream\n')[1].slice(0,-9)
    if(stream.length!==+s.match(/\/Length (\d+)/)[1]||!stream.endsWith('Q\n')||!stream.includes('AI PAPERS'))throw Error('Malformed header')
    if(body.replace(/\/Contents \[.*?\]/,'')!==objects[id].replace(/\/Contents\s*(?:\[\s*\d+ 0 R\s*\]|\d+ 0 R)/,'')||!objects[id].includes(m[2]+' 0 R'))throw Error('Lost page details')
  }
  return out
}
for(const file of process.argv.slice(2)){
  const item=manifest.find(row=>row.path===file)
  if(!item)throw Error('Outside the series manifest: '+file)
  const original=fs.readFileSync(file).toString('latin1')
  const result=series(item,original,inflate)
  fs.writeFileSync(file,Buffer.from(result,'latin1'))
  console.log('Formatted',file)
}
