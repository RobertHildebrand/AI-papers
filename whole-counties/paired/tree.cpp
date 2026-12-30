// Connected recursive partitions and whole-county local improvement.
// Inputs are zero-based graph indices. A failed search has no proof status.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <numeric>
#include <random>
#include <vector>
#include <utility>
#include <set>
using namespace std;
using Clock=chrono::steady_clock;
using Vec=vector<int>;
struct Search {
 int n,k,nc,L,U; const int *p,*c; vector<Vec> g; Vec cnt,uf,par,sub,ord,inside,delta;
 mt19937 randgen; Clock::time_point stop; int fuel;
 int randInt(int m){return randgen()%m;}
 int find(int i){while(uf[i]!=i){uf[i]=uf[uf[i]];i=uf[i];}return i;}
 bool expired(){return Clock::now()>stop;}
 int val(const Vec& A){int v=0;for(int i:A)v+=p[i];return v;}
 bool divide(const Vec& A,int r,vector<Vec>& result){
  if(r==1){int v=val(A);if(v<L||v>U||A.empty())return false;result.push_back(A);return true;}
  if((int)A.size()<r||expired()||fuel<0)return false;
  int total=val(A);
  Vec local(nc);for(int i:A){local[c[i]]++;inside[i]=1;}
  using Edge=pair<int,int>;vector<Edge> internal,external;
  for(int i:A)for(int j:g[i])if(j>i&&inside[j]){
   (c[i]==c[j]&&local[c[i]]==cnt[c[i]]?internal:external).emplace_back(i,j);
  }
  for(int i:A)inside[i]=0;
  int tries=A.size()<60?22:10;
  int start=result.size();
  vector<Edge> tre;Vec sorted;sorted.reserve(A.size());
  vector<Vec> adj(A.size());
  for(int rep=0;rep<tries&&fuel-->0;rep++){
   if(expired())return false;
   int l=0;for(int i:A){uf[i]=i;ord[i]=l;adj[l++].clear();par[i]=-2;sub[i]=p[i];}
   shuffle(internal.begin(),internal.end(),randgen);shuffle(external.begin(),external.end(),randgen);
   auto add=[&](Edge e){auto [i,j]=e;int a=find(i),b=find(j);if(a!=b){uf[a]=b;adj[ord[i]].push_back(j);adj[ord[j]].push_back(i);}};
   int pref=rep<tries/2?internal.size():randInt(internal.size()+1);
   for(int i=0;i<pref;i++)add(internal[i]);
   for(auto e:external)add(e);
   for(int i=pref;i<(int)internal.size();i++)add(internal[i]);
   int root=A[randInt(A.size())];sorted.clear();sorted.push_back(root);par[root]=-1;
   for(size_t z=0;z<sorted.size();z++){int i=sorted[z];for(int j:adj[ord[i]])if(j!=par[i]){par[j]=i;sorted.push_back(j);}}
   if(sorted.size()!=A.size())return false;
   double best=1e30;int v=-1,h=0;
   for(int z=(int)A.size()-1;z>0;--z){
    int i=sorted[z],j=par[i],s=sub[i];sub[j]+=s;
    int lo=max({1,(s+U-1)/U,r-(total-s)/L}),hi=min({r-1,s/L,r-(total-s+U-1)/U});
    if(lo>hi)continue;
    int a=max(lo,min(hi,int(double(s)*r/total+.5)));
    double loss=abs(double(s)*r/total-a)/min(a,r-a);
    double score=loss*total/r/(U-L)+.3*abs(2*a-r)/r+randInt(1000)*.00045;
    if(c[i]==c[j]&&local[c[i]]==cnt[c[i]])score+=2.;
    if(score<best){best=score;v=i;h=a;}
   }
   if(v<0)continue;
   Vec B,C;for(int i:sorted){inside[i]=(i==v||(par[i]>=0&&inside[par[i]]));(inside[i]?B:C).push_back(i);}
   for(int i:A)inside[i]=0;
   if(h>r-h){swap(B,C);h=r-h;}
   if(divide(B,h,result)&&divide(C,r-h,result))return true;
   result.resize(start);
  }
  return false;
 }
 int score(const vector<Vec>& D){
  int w=0;for(auto& A:D){for(int i:A)if(++delta[c[i]]==cnt[c[i]])w++;for(int i:A)delta[c[i]]=0;}return w;
 }
 int run(int *labels,int goal,int* stats){
  vector<Vec> D;Vec all(n);iota(all.begin(),all.end(),0);
  if(labels[0]>=0){D.resize(k);for(int i:all)D[labels[i]].push_back(i);}
  int best=D.empty()?-1:score(D);vector<Vec> bestD=D;
  while(!expired()&&best<goal){
   stats[0]++;fuel=250+10*k;
   if(D.empty()){
    if(!divide(all,k,D)){D.clear();continue;}
    best=score(D);bestD=D;for(int a=0;a<k;a++)for(int i:D[a])labels[i]=a;stats[1]++;continue;
   }
   if(k==1)break;
   int count=min(k,2+(randInt(6)==0?1+randInt(3):0));
   Vec chosen={randInt(k)},used(k);used[chosen[0]]=1;
   for(int d=1;d<count;d++){
    int nb=-1,num=0;for(int a:chosen)for(int i:D[a])for(int j:g[i])if(!used[labels[j]]&&randInt(++num)==0)nb=labels[j];
    if(nb<0)break;
    chosen.push_back(nb);used[nb]=1;
   }
   vector<Vec> old,proposed;Vec group;
   for(int a:chosen){old.push_back(D[a]);group.insert(group.end(),D[a].begin(),D[a].end());}
   if(!divide(group,chosen.size(),proposed))continue;
   int diff=score(proposed)-score(old);
   if(diff<0&&randInt(100)>1)continue;
   for(int a=0;a<(int)chosen.size();a++){D[chosen[a]]=move(proposed[a]);for(int i:D[chosen[a]])labels[i]=chosen[a];}
   if(score(D)>best){best=score(D);bestD=D;stats[1]++;}
   if(randInt(80)==0){D=bestD;for(int a=0;a<k;a++)for(int i:D[a])labels[i]=a;}
  }
  for(int a=0;a<(int)bestD.size();a++)for(int i:bestD[a])labels[i]=a;
  return best;
 }
};
extern "C" int improve(int n,int k,int nc,int L,int U,int m,const int*p,const int*c,const int*e,int*labels,int goal,int seed,int millis,int*stats){
 Search s;s.n=n;s.k=k;s.nc=nc;s.L=L;s.U=U;s.p=p;s.c=c;s.randgen.seed(seed);s.g.resize(n);s.cnt.resize(nc);s.delta.resize(nc);
 for(auto a:{&s.uf,&s.par,&s.sub,&s.ord,&s.inside})a->resize(n);
 for(int i=0;i<n;i++)s.cnt[c[i]]++;
 for(int i=0;i<2*m;i+=2){s.g[e[i]].push_back(e[i+1]);s.g[e[i+1]].push_back(e[i]);}
 s.stop=Clock::now()+chrono::milliseconds(millis);return s.run(labels,goal,stats);
}
