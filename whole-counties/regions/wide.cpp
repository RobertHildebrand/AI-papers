#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
#include <unordered_map>
using namespace std;
using M=__uint128_t;
istream& operator>>(istream& in,M& v){string s;in>>s;v=0;for(auto c:s)v=v*10+c-'0';return in;}
ostream& operator<<(ostream& out,M v){if(v>=10)out<<(v/10);return out<<int(v%10);}
int spare;int L,U,N,W[128],D[128];M E[128],A,all;
int ix(M a){return (uint64_t(a)? __builtin_ctzll(a):64+__builtin_ctzll(a>>64));}
int pc(M a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
#define FOR(j,v) for(M tmp##j=(v),j; tmp##j && ((j=ix(tmp##j)),true);tmp##j&=tmp##j-1)
int pop(M v){int p=0;FOR(i,v)p+=W[i];return p;}
int base(M v){int p=0;FOR(i,v&A)p+=D[i];return p;}
M grow(M h,M v){M p=h;while(h){M t=0;FOR(i,h)t|=E[i];h=t&v&~p;p|=h;}return p;}
int kmin(int w){return (w+U-1)/U;}
bool possible(M v,int d,int bonus){
 if(!d)return false;
 if(!(v&A))return d==1;
 if(d+spare<=base(v))return false;
 // Check that the anchors can communicate through whole counties in shared districts.
 M visited=(v&A)&-(v&A);
 while(visited!=(v&A)){
  int r[128];M queue=visited;
  FOR(i,v)r[i]=(visited>>i)&1?0:U+1;
  M old=visited;
  while(queue){
   int i=ix(queue); queue&=queue-1;
   FOR(j,E[i]&v){
    if((A>>j)&1){visited|=M(1)<<j;continue;}
    if(r[j]>r[i]+W[j]){r[j]=r[i]+W[j];queue|=M(1)<<j;}
   }
  }
  if(old==visited)return false;
 }
 // Every whole county in this component must reach an anchor via whole counties in its own district.
 M reach=v&A;int dist[128];FOR(i,v)dist[i]=v&A&(M(1)<<i)?0:U+1;
 while(reach){int i=ix(reach);reach&=reach-1;
  FOR(j,E[i]&v&~A)if(dist[j]>dist[i]+W[j]){dist[j]=dist[i]+W[j];reach|=M(1)<<j;}}
 FOR(i,v&~A)if(dist[i]>U)return false;
 return true;
}
struct G{M c;int d;};
vector<G> pool[129],stacked;
void make(M v,M front,M ban,int p,int s,int limit){
 int q=kmin(p);
 if(q*L<=p&&possible(v,q,0))pool[s].push_back({v,q});
 if(s==limit)return;
 while(front){int a=ix(front);M b=M(1)<<a;front^=b;
 make(v|b,(front|E[a])&~(ban|v|b),ban,p+W[a],s+1,limit);ban|=b;}
}
long tries=0,found=0;
void dfs(M,int,int,int,int,int);
void bigger(M v,int n,int k,int r,int s,M z,M front,M ban,int p,int t){
 if(t>=s){
  int q=kmin(p);
  if(q*L<=p&&possible(z,q,0)){
   if(stacked.empty()||pc(stacked.back().c)<t||stacked.back().c<z){
    int cost=max(0,base(z)+1-q);spare-=cost;stacked.push_back({z,q});dfs(v^z,n-t,k-q,r-1,t,0);stacked.pop_back();spare+=cost;
   }
  }
 }
 if(t>=n/r)return;
 while(front){int i=ix(front);M b=M(1)<<i;front^=b;
  bigger(v,n,k,r,s,z|b,((front|E[i])&v)&~(ban|z|b),ban,p+W[i],t+1);ban|=b;
 }
}

void dfs(M v,int n,int k,int r,int s,int h){
 tries++;
 if(!r)return;
 int low=0,high=0,z=0;
 for(M rest=v;rest;){
  M m=grow(rest&-rest,rest);rest^=m;int w=pop(m);
  if(pc(m)<s||kmin(w)>w/L)return;
  low+=kmin(w);high+=w/L;z++;
 }
 if(z>r||low>k||high<k||k-r+spare<base(v))return;
 if(r==1){
  if(!possible(v,k,0))return;
  for(auto t:stacked)cout<<t.c<<" "<<t.d<<" ";
  cout<<v<<" "<<k<<endl;++found;return;
 }
 if(n/r>7){FOR(i,v)bigger(v,n,k,r,max(s,8),M(1)<<i,E[i]&v&~((M(2)<<i)-1),(M(1)<<i)-1,W[i],1);}
 for(int t=s;t<=min(n/r,7);t++)for(int i=(t==s?h:0);i<(int)pool[t].size();i++){
  auto g=pool[t][i];if((g.c&v)!=g.c)continue;
  int cost=max(0,base(g.c)+1-g.d);if(cost>spare)continue;spare-=cost;stacked.push_back(g);dfs(v^g.c,n-t,k-g.d,r-1,t,i+1);stacked.pop_back();spare+=cost;
 }
}
int main(int argc,char**argv){spare=atoi(argv[1]);
 int k,r;cin>>L>>U>>N>>k>>r;
 for(int i=0;i<N;i++){cin>>W[i]>>D[i]>>E[i];if(D[i])A|=M(1)<<i;}
 all=(M(1)<<N)-1;int lim=7;
 for(int i=0;i<N;i++)make(M(1)<<i,E[i]&~((M(2)<<i)-1),(M(1)<<i)-1,W[i],1,lim);
 cerr<<"cols ";for(int i=1;i<=lim;i++)cerr<<pool[i].size()<<" ";cerr<<endl;
 dfs(all,N,k,r,1,0);cerr<<"visits "<<tries<<" found "<<found<<endl;
}
