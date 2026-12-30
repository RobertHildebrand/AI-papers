#include <algorithm>
#include <chrono>
#include <random>
#include <vector>
#include <climits>
using namespace std;
struct UF{
 vector<int>p;
 UF(int n):p(n,-1){}
 int f(int x){return p[x]<0?x:p[x]=f(p[x]);}
 bool join(int a,int b){a=f(a);b=f(b);if(a==b)return false;if(p[a]>p[b])swap(a,b);p[a]+=p[b];p[b]=a;return true;}
};
using Edge=pair<int,int>;
extern "C" int improve(int N,int M,int K,int C,int *pop,int *county,int *bg,int *ends,int *ans,int L,int U,int seed,double seconds,int goal,int coarse){
 using clock=chrono::steady_clock;
 auto stop=clock::now()+chrono::duration<double>(seconds);
 mt19937 gen(seed);vector<int> owner(C,-1);
 for(int i=0;i<N;i++){int &v=owner[county[i]];if(v==-1)v=ans[i];else if(v!=ans[i])v=-2;}
 UF orig(N);
 for(int i=0;i<2*M;i+=2){
  int a=ends[i],b=ends[i+1];
  if(county[a]==county[b]&&ans[a]==ans[b]&&(owner[county[a]]>=0||(coarse&&bg[a]==bg[b])))orig.join(a,b);
 }
 vector<int> id(N,-1),x,c,w;
 for(int i=0;i<N;i++){
  int a=orig.f(i);if(id[a]<0){id[a]=x.size();x.push_back(ans[i]);c.push_back(county[i]);w.push_back(0);}
  id[i]=id[a];w[id[i]]+=pop[i];
 }
 int n=x.size();vector<vector<int>> adj(n),V(K);
 for(int i=0;i<2*M;i+=2){int a=id[ends[i]],b=id[ends[i+1]];if(a!=b){adj[a].push_back(b);adj[b].push_back(a);}}
 vector<int> cnt(K*C),pos(n);
 int cur=-C;
 for(int i=0;i<n;i++){V[x[i]].push_back(i);cur+=cnt[x[i]*C+c[i]]++==0;}
 int best=cur;vector<int> saved=x;
 int it=0;
 while(best>goal&&clock::now()<stop){
  it++;
  int a=gen()%K;
  vector<int>B; vector<char>used(K);
  for(int u:V[a])for(int v:adj[u])if(x[v]!=a&&!used[x[v]]){B.push_back(x[v]);used[x[v]]=1;}
  if(B.empty())continue;
  int b=B[gen()%B.size()];
  int old=0;for(int j=0;j<C;j++)old+=cnt[a*C+j]&&cnt[b*C+j];
  if(!old&&gen()%4)continue;
  vector<int> T=V[a];T.insert(T.end(),V[b].begin(),V[b].end());
  int m=T.size();
  for(int i=0;i<m;i++)pos[T[i]]=i;
  vector<Edge> e[3];int mode=gen()%10;
  for(int u:T)for(int v:adj[u])if(u<v&&(x[v]==a||x[v]==b)){
   int d=c[u]!=c[v]?2:0;
   if(!d&&mode<6&&x[u]!=x[v])d=1;
   if(mode==9&&gen()%4==0)d=2;
   e[d].push_back({pos[u],pos[v]});
  }
  vector<vector<int>> g(m);UF tree(m);
  for(auto &l:e){shuffle(l.begin(),l.end(),gen);for(auto [i,j]:l)if(tree.join(i,j)){g[i].push_back(j);g[j].push_back(i);}}
  vector<int> order={0},par(m,-1),mass(m),sz(m,1);
  for(int h=0;h<(int)order.size();h++){int i=order[h];mass[i]=w[T[i]];for(int j:g[i])if(j!=par[i]){par[j]=i;order.push_back(j);}}
  if((int)order.size()!=m)return -1;
  for(int h=m-1;h;h--){int i=order[h];mass[par[i]]+=mass[i];sz[par[i]]+=sz[i];}
  int cost=INT_MAX,chosen=-1,ties=0;
  vector<int> side(C),stack={0};order.clear();
  while(!stack.empty()){int i=stack.back();stack.pop_back();order.push_back(i);for(int j:g[i])if(par[j]==i)stack.push_back(j);}
  for(int h=1;h<m;h++){
   int i=order[h],v=mass[i];if(v<L||v>U||mass[0]-v<L||mass[0]-v>U)continue;
   fill(side.begin(),side.end(),0);
   for(int j=h;j<h+sz[i];j++)side[c[T[order[j]]]]++;
   int val=0;
   for(int j=0;j<C;j++)if(side[j]&&side[j]<cnt[a*C+j]+cnt[b*C+j]){
    if(owner[j]>=0){val=INT_MAX;break;}val++;
   }
   if(val<cost){cost=val;chosen=h;ties=1;}
   else if(val==cost&&gen()%(++ties)==0)chosen=h;
  }
  if(chosen<0||cost==INT_MAX||cost>old)continue;
  auto update=[&](int u,int d){x[u]=d;V[d].push_back(u);cnt[d*C+c[u]]++;};
  for(int u:T)cnt[x[u]*C+c[u]]--;
  V[a].clear();V[b].clear();
  for(int h=0;h<m;h++)update(T[order[h]],h>=chosen&&h<chosen+sz[order[chosen]]?a:b);
  cur+=cost-old;
  if(cur<best){best=cur;saved=x;}
 }
 for(int i=0;i<N;i++)ans[i]=saved[id[i]];
 return it;
}
