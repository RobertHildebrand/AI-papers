from render import *
def save(name,records):
 with (out/name).open('w') as f:
  w=csv.DictWriter(f,records[0].keys(),lineterminator='\n');w.writeheader();w.writerows(records)
plans=[];districts=[];counties=[];details=[]
for s in sorted(refs):
 z=np.load(cache/(s+'.npz'));pop=z['pop'];land=z['land'];ids=z['ids'];a=z['counties']
 cases=[k for k in rows if k[:2]==s];N=len(ids)
 with zipfile.ZipFile(out/'assignments'/(s+'.zip'),'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as f:
  with f.open(s+'.csv','w') as g:
   g.write(('GEOID20,POP20,'+','.join(cases)+'\n').encode())
   vals=[pop.tolist()]+[(labels(k)+1).tolist() for k in cases]
   g.writelines(b','.join([key]+[str(v).encode() for v in line])+b'\n' for key,*line in zip(ids,*vals))
 for k in cases:
  r=rows[k];x=labels(k);q=int(r['k']);nc=len(refs[s][0]);ideal=pop.sum()/q
  def tab(weights):return np.bincount(a*q+x,weights=weights,minlength=q*nc).reshape(nc,q).astype('int64')
  b=tab(None);p=tab(pop);area=tab(land);hits=b>0;d=hits.sum(1);e=hits.sum(0);v=p.sum(0)
  assert (sum(d==1),d.sum()-nc)==(int(r['whole']),int(r['upper']))
  assert e.min()>0 and v.min()>=int(r['L']) and v.max()<=int(r['U'])
  plans.append(dict(r,state=states[s],chamber=chamber(k),blocks=N,zero_pop_blocks=sum(pop==0),population=pop.sum(),ideal=round(ideal,3),min_population=v.min(),max_population=v.max(),max_abs_pct=round(100*np.max(abs(v/ideal-1)),5),max_districts_per_county=d.max(),max_counties_per_district=e.max(),single_county_districts=sum(e==1),people_in_divided_counties=p[d>1].sum(),land_km2=round(land.sum()/1e6,3)))
  for j in range(q):
   districts.append(dict(case=k,district=j+1,population=v[j],deviation_pct=round(100*(v[j]/ideal-1),5),blocks=b[:,j].sum(),land_km2=round(area[:,j].sum()/1e6,4),counties=e[j],whole_counties=hits[d==1,j].sum(),divided_counties=hits[d>1,j].sum()))
  for i,fips in enumerate(refs[s][0]):
   counties.append(dict(case=k,county_fips=fips,population=p[i].sum(),blocks=b[i].sum(),districts=d[i],splits=d[i]-1,largest_piece_population=p[i].max()))
   for j in np.flatnonzero(hits[i]):
    details.append(dict(case=k,county_fips=fips,district=j+1,population=p[i,j],blocks=b[i,j],land_m2=area[i,j]))
 print(s,flush=True)
for name,records in zip(['plans','districts','counties','intersections'],[plans,districts,counties,details]):save(name+'.csv',records)
