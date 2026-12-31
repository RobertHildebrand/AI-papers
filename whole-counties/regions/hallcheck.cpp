#include <iostream>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <stdexcept>
using namespace std;
using M=uint64_t;
struct Row {M whole; int anchors,weight;};
int indexof(M x){return __builtin_ctzll(x);}
int size_of(M x){return __builtin_popcountll(x);}
struct Test {
 int n,a,q,e,L,U,W[64],id[64],pop[12]={};
 M edge[64],all,split=0;
 vector<Row> by[64],shared,chosen;
 long nodes=0;
 void generate(M v,M front,M ban,int T,int p){
  if(++nodes>4000000)throw overflow_error("support cap");
  Row r={v&~split,T,p};
  if(!r.whole && size_of(T)>1)shared.push_back(r);
  for(M t=r.whole;t;t&=t-1)by[indexof(t)].push_back(r);
  while(front){
   int j=indexof(front);M b=M(1)<<j;front^=b;
   int w=p+(id[j]<0?W[j]:0);
   if(w<=U)generate(v|b,(front|edge[j])&~(ban|v|b),ban,T|(id[j]<0?0:1<<id[j]),w);
   ban|=b;
  }
 }
 bool finish(int k){
  // Remaining districts each have one anchor and no whole county.
  int low[12],high[12],nl=0,nh=0;
  for(int i=0;i<a;i++){
   int l=0,h=0,count=0;
   for(auto r:chosen)if(r.anchors&(1<<i)){
    count++;h+=U-r.weight;
    if(r.anchors==(1<<i))l+=max(0,L-r.weight);
   }
   if(l>pop[i])return false;
   low[i]=max({0,2-count,(pop[i]-h+U-1)/U});
   high[i]=(pop[i]-l)/L;
   if(low[i]>high[i])return false;
   nl+=low[i];nh+=high[i];
  }
  if(k<nl||k>nh)return false;
  for(int S=1;S<(1<<a);S++){
   int p=0,l=0,h=0;
   for(int t=S;t;t&=t-1){
    int i=indexof(t);p+=pop[i];l+=low[i];h+=high[i];
   }
   int least=L*max(l,k-(nh-h)),most=U*min(h,k-(nl-l));
   for(auto r:chosen){
    if(!(r.anchors&~S))least+=max(0,L-r.weight);
    if(r.anchors&S)most+=U-r.weight;
   }
   if(p<least||p>most)return false;
  }
  return true;
 }
 bool solve(M rem,int k,int b,int start){
  if(++nodes>600000000)throw overflow_error("search cap");
  int need=0,component[12];
  for(int i=0;i<a;i++){
   int cnt=0,w=pop[i];
   for(auto r:chosen)if(r.anchors&(1<<i)){w+=r.weight;cnt++;}
   need+=max(0,max(2,(w+U-1)/U)-cnt);
   component[i]=1<<i;
  }
  if(need>k+b)return false;
  if(!e)for(auto r:chosen)if(size_of(r.anchors)>1){
   int C=0;
   for(int t=r.anchors;t;t&=t-1){
    int part=component[indexof(t)];
    if(part&C)return false;
    C|=part;
   }
   for(int t=C;t;t&=t-1)component[indexof(t)]=C;
  }
  if(!rem && b<=e && finish(k))return true;
  if(!k||(!rem&&!b))return false;
  int best=-1,limit=2000000;
  for(M t=rem;t;t&=t-1){
   int j=indexof(t),cnt=0;
   for(auto r:by[j])if(!(r.whole&~rem)&&size_of(r.anchors)<=b+1&&++cnt>=limit)break;
   if(!cnt)return false;
   if(cnt<limit)best=j,limit=cnt;
   if(limit==1)break;
  }
  const auto &rows=rem?by[best]:shared;
  for(int j=start;j<(int)rows.size();j++){
   auto r=rows[j];int d=b+1-size_of(r.anchors);
   if(d<0||(r.whole&~rem))continue;
   chosen.push_back(r);
   if(solve(rem^r.whole,k-1,d,rem?0:j))return true;
   chosen.pop_back();
  }
  return false;
 }
 int run(){
  cin>>n>>a>>q>>e>>L>>U;
  if(n<=0||n>63||a<1||a>10)throw runtime_error("unsupported size");
  all=(M(1)<<n)-1;
  for(int i=0;i<n;i++){
   cin>>W[i]>>id[i]>>edge[i];
   if(id[i]>=0){pop[id[i]]=W[i];split|=M(1)<<i;}
  }
  if(!cin)throw runtime_error("input");
  M ban=0;
  for(M t=split;t;t&=t-1){
   int i=indexof(t);M b=M(1)<<i;
   generate(b,edge[i]&~ban,ban,1<<id[i],0);ban|=b;
  }
  return solve(all&~split,q,a-1+e,0);
 }
};
int main(){
 Test t;
 try{int ans=t.run();cout<<ans<<" "<<t.nodes<<endl;}
 catch(const overflow_error&){cout<<2<<" "<<t.nodes<<endl;}
}
