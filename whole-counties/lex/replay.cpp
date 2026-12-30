// Independent block-level traversal for the archived experiments. Inputs stay in GEOID order.
#include <cstdint>
#include <algorithm>
#include <vector>
#include <limits>
using namespace std;
extern "C" int verify_all(int n,int m,int k,int nc,int lower,int upper,int runs,
 const uint8_t *degree,const uint32_t *offset,const uint32_t *pop,
 const uint32_t *county,const uint16_t *labels,int *out) {
 vector<int> ptr(n+1),nodes(2*m),fill(n);
 int h=0;
 for(int i=0;i<n;++i)for(int j=0;j<degree[i];++j){
  if(h>=m || offset[h]==0 || offset[h]>=uint32_t(n-i))return -1;
  int b=i+offset[h++]; ++ptr[i+1]; ++ptr[b+1];
 }
 if(h!=m)return -2;
 for(int i=0;i<n;++i)ptr[i+1]+=ptr[i];
 h=0;
 for(int i=0;i<n;++i)for(int j=0;j<degree[i];++j){
  int b=i+offset[h++]; nodes[ptr[i]+fill[i]++]=b;nodes[ptr[b]+fill[b]++]=i;
 }
 for(int t=0;t<runs;t++){
  auto x=labels+size_t(t)*n;
  vector<int> first(nc,-1),stack;
  vector<uint8_t> used(k),seen(n);
  vector<int64_t> weights(k);
  for(int i=0;i<n;i++){
   int a=x[i],c=county[i];if(a>=k||c>=nc)return -3;
   weights[a]+=pop[i];
   if(first[c]==-1)first[c]=a;else if(first[c]!=a)first[c]=-2;
   if(seen[i])continue;
   if(used[a])return -4;
   seen[i]=used[a]=1;stack.push_back(i);
   while(!stack.empty()){
    int v=stack.back();stack.pop_back();
    for(int j=ptr[v];j<ptr[v+1];++j){
     int u=nodes[j];if(!seen[u] && x[u]==a){stack.push_back(u);seen[u]=1;}
    }
   }
  }
  if(count(used.begin(),used.end(),1)!=k)return -5;
  auto b=minmax_element(weights.begin(),weights.end());
  if(*b.first<lower||*b.second>upper)return -6;
  out[3*t]=count_if(first.begin(),first.end(),[](int x){return x>=0;});
  out[3*t+1]=*b.first;out[3*t+2]=*b.second;
 }
 return 0;
}
