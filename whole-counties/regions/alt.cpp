#include <iostream>
#include <vector>
using namespace std;
using Mask=__uint128_t;
int n,lo,hi,w[100],cost[100],target;
Mask edge[100],split;
int first(Mask x){return uint64_t(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int sizeM(Mask x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
Mask bit(int i){return Mask(1)<<i;}
long solutions=0;
vector<Mask> chosen;
void search(Mask,int,int,int,int);
void extend(Mask rest,int k,int r,int s,int extra,Mask used,Mask avail,Mask forbidden,int p,int b){
 int t=sizeM(used),q=(p+hi-1)/hi;
 if(t>=s&&p>=q*lo&&(q==1||b)&&b<q+extra&&
   (chosen.empty()||s<t||chosen.back()<used)){
   chosen.push_back(used);search(rest^used,k-q,r-1,t,extra-max(0,b+1-q));chosen.pop_back();
 }
 if((t+1)*r>sizeM(rest))return;
 while(avail){
  int j=first(avail);Mask x=bit(j);
  forbidden|=x;avail^=x;
  extend(rest,k,r,s,extra,used|x,(used?avail:0)|(edge[j]&rest&~forbidden),forbidden,p+w[j],b+cost[j]);
 }
}
void search(Mask rest,int k,int r,int s,int extra){
 if(k<r)return;
 int components=0;
 for(Mask z=rest;z;){
  Mask f=z&-z; int p=0,t=0;
  while(f){int i=first(f);z^=bit(i);f=(f|edge[i])&z;p+=w[i];t++;}
  if(t<s||++components>r||p/lo<(p+hi-1)/hi)return;
 }
 if(r==1){
  int p=0,b=0;Mask reach=rest&-rest,done=0;
  while(reach){int i=first(reach);done|=bit(i);reach=(reach|edge[i])&rest&~done;p+=w[i];b+=cost[i];}
  if(done!=rest||p<lo*k||p>hi*k||(!b&&k!=1)||b>=k+extra)return;
  ++solutions;
  for(auto u:chosen){while(u){cout<<n-1-first(u)<<",";u&=u-1;}cout<<" ";}
  while(rest){cout<<n-1-first(rest)<<",";rest&=rest-1;}cout<<endl;return;
 }
 extend(rest,k,r,s,extra,0,rest,0,0,0);
}
int main(){
 int k,r;cin>>lo>>hi>>n>>k>>r>>target;
 for(int i=n-1;i>=0;i--){int d;cin>>w[i]>>cost[i]>>d;while(d--){int j;cin>>j;edge[i]|=bit(n-1-j);}}
 search(bit(n)-1,k,r,1,target+r-k);cerr<<solutions<<endl;
}
