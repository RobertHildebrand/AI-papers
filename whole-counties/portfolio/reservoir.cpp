// Heuristic assignment of whole counties to districts adjoining split components.
// All failures are heuristic, never certificates.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <vector>
using namespace std;
using Mask=unsigned __int128;
using Timer=chrono::steady_clock;
static Mask bit(int i){return Mask(1)<<i;}
static int first(Mask x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
static int sizeOf(Mask x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
struct Planner{
 struct Row{Mask A,B;int v;};
 int n,L,U,mode; const int *p;
 Mask g[128]={},comp[128]={},S=0,extra[128]={},touch[128]={};
 vector<Row> rows;
 long long count=0,fuel=0;
 Timer::time_point until;
 struct Stop{};
 void tick(){if(!(++fuel%4096)&&Timer::now()>=until)throw Stop{};}
 int pop(Mask w){int s=0;for(;w;w&=w-1)s+=p[first(w)];return s;}
 Mask part(Mask w){
  Mask q=w&-w,a=q;
  while(q){int i=first(q);q&=q-1;Mask add=g[i]&w&~a;q|=add;a|=add;}
  return a;
 }
 bool feasible(Mask w){
  Mask c[12];int mass[12],m=0;
  while(w){
   if(m>=10)return false;
   c[m]=part(w);mass[m]=pop(c[m]);w^=c[m];++m;
  }
  for(int mask=1;mask<(1<<m);mask++){
   tick();Mask C=0;int lo=0;
   for(int j=mask;j;j&=j-1){int a=__builtin_ctz(j);C|=c[a];lo+=mass[a];}
   int hi=lo;
   for(auto &r:rows)if(r.B&C){
    lo-=U-r.v;if(!(r.B&~C))hi-=max(0,L-r.v);
   }
   if(hi<0||max(0,(lo+U-1)/U)>hi/L)return false;
  }
  return true;
 }
 bool grow(Mask w,Mask A,Mask B,int v,Mask F,Mask off){
  tick();
  if(v>=L||v+pop(B)>=L){
   rows.push_back({A,B,v});
   if(dfs(w^A))return true;
   rows.pop_back();
  }
  while(F){
   int i=first(F);F&=F-1;off|=bit(i);
   if(v+p[i]>U)continue;
   if(grow(w,A|bit(i),B|touch[i],v+p[i],F|(extra[i]&w&~off),off))return true;
  }
  return false;
 }
 bool dfs(Mask w){
  ++count;if(!feasible(w|S))return false;
  if(!w)return true;
  int i=-1;double best=-1e30;
  for(Mask R=w;R;R&=R-1){
   int a=first(R);
   double v=double(p[a])/U;
   int d=sizeOf(g[a]&w),s=sizeOf(g[a]&S);
   double scores[]={v,v-.2*d,v-.1*(d+s),v-.5*d,v+.2*(s>0),v-.25*s,v+.2*d,v-.2*sizeOf(extra[a]&w)};
   if(scores[mode]>best){i=a;best=scores[mode];}
  }
  return grow(w,bit(i),touch[i],p[i],extra[i]&w&~bit(i),bit(i));
 }
};
extern "C" long long search(int n,int L,int U,int *p,int *adj,int *split,int mode,int ms,int *labels){
 Planner h;h.n=n;h.L=L;h.U=U;h.p=p;h.mode=mode;
 Mask w=0;
 for(int i=0;i<n;++i){
  w|=bit(i);if(split[i])h.S|=bit(i);
  for(int j=0;j<n;j++)if(adj[n*i+j]&&(split[i]||split[j]||p[i]+p[j]<=U))h.g[i]|=bit(j);
 }
 for(Mask r=h.S;r;){Mask C=h.part(r);r^=C;for(Mask t=C;t;t&=t-1)h.comp[first(t)]=C;}
 for(int i=0;i<n;i++){
  for(Mask r=h.g[i]&h.S;r;r&=r-1)h.touch[i]|=h.comp[first(r)];
  h.extra[i]=h.g[i];
  for(Mask r=h.touch[i];r;r&=r-1)h.extra[i]|=h.g[first(r)];
 }
 h.until=Timer::now()+chrono::milliseconds(ms);
 try{
  if(!h.dfs(w^h.S))return 0;
 }catch(Planner::Stop&){return -h.count;}
 int j=0;
 for(auto r:h.rows){
  for(Mask t=r.A;t;t&=t-1)labels[first(t)]=j;
  ++j;
 }
 return h.count;
}
