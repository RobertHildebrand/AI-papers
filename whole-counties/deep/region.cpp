#include <algorithm>
#include <cmath>
#include <vector>
#include <random>
#include <numeric>
#include <chrono>
using namespace std;
using V=vector<int>;using Clock=chrono::steady_clock;
struct Balance{
 int n,k,L,U;const int *p;vector<V> g,D;V lab,w,par,t,id,seen,sz;int epoch=0;mt19937 r;
 int pick(int q){return r()%q;}
 double random(){return (r()+.5)/4294967296.;}
 double cost(int x){
  int a=x/50000000;x%=50000000;
  int q=a?max(2,int(round(2.*x/(L+U)))):1;
  double z=double(max({0,q*L-x,x-q*U}))/(U-L);
  return z*(1+.08*z)+(z>0?.04:0);
 }
 void assign(int a,V &A){
  D[a]=A;w[a]=0;for(int i:A){lab[i]=a;w[a]+=p[i];}
 }
 bool tree(const V &A){
  ++epoch;for(int i:A){seen[i]=epoch;t[i]=p[i];sz[i]=1;}
  id.clear();V front;int root=A[pick(A.size())];par[root]=-1;front.push_back(root);seen[root]=0;
  while(front.size()){
   int j=pick(front.size()),i=front[j];front[j]=front.back();front.pop_back();id.push_back(i);
   for(int b:g[i])if(seen[b]==epoch){seen[b]=0;par[b]=i;front.push_back(b);}
  }
  if(id.size()!=A.size())return false;
  for(int j=id.size()-1;j>0;j--){int i=id[j];t[par[i]]+=t[i];sz[par[i]]+=sz[i];}
  return true;
 }
 void separate(int v,V &B,V &C){
  ++epoch;for(int i:id){if(i==v||(par[i]>=0&&seen[par[i]]==epoch)){seen[i]=epoch;B.push_back(i);}else C.push_back(i);}
 }
 bool start(const V &A,int a,int m){
  if(m==1){assign(a,const_cast<V&>(A));return true;}
  if((int)A.size()<m||!tree(A))return false;
  double best=1e99;int v=-1,q=0;int total=t[id[0]]%50000000;
  for(int j=1;j<(int)id.size();j++){
   int i=id[j];int l=max(1,m-(int)A.size()+sz[i]),h=min(m-1,sz[i]);
   if(l>h)continue;
   int b=max(l,min(h,int(double(t[i]%50000000)*m/max(1,total)+.5)));
   double e=abs(double(t[i]%50000000)*m/max(1,total)-b)/min(b,m-b)+.15*abs(2*b-m)/m+random()*.05;
   if(e<best){v=i;best=e;q=b;}
  }
  if(v==-1)return false;
  V B,C;separate(v,B,C);
  return start(B,a,q)&&start(C,a+q,m-q);
 }
 bool one(int a,int b,int i,double temp){
  int x=w[a]-p[i],y=w[b]+p[i];
  double d=cost(x)+cost(y)-cost(w[a])-cost(w[b]);
  if(D[a].size()<2||d>0&&random()>exp(-d/temp))return false;
  ++epoch;seen[i]=epoch;id.clear();int s=D[a][0]==i?D[a][1]:D[a][0];id.push_back(s);seen[s]=epoch;
  for(int u=0;u<(int)id.size();u++)for(int j:g[id[u]])if(lab[j]==a&&seen[j]!=epoch){seen[j]=epoch;id.push_back(j);}
  if(id.size()+1!=D[a].size())return false;
  D[a]=id;D[b].push_back(i);lab[i]=b;w[a]=x;w[b]=y;return true;
 }
 void step(double temp){
  int a=pick(k);
  if(pick(4)){
   int s=pick(k);
   for(int j=0;j<k;j++){int h=(s+j)%k;if(cost(w[h])>0){a=h;break;}}
  }
  int b=-1,c=-1,e=-1,count=0;
  for(int i:D[a])for(int j:g[i])if(lab[j]!=a&&!pick(++count)){b=lab[j];c=i;e=j;}
  if(b<0)return;
  if(pick(3)){if(pick(2))one(a,b,c,temp);else one(b,a,e,temp);return;}
  V A=D[a];A.insert(A.end(),D[b].begin(),D[b].end());if(!tree(A))return;
  int v=-1;double best=cost(w[a])+cost(w[b])-temp*log(random());
  for(int j=1;j<(int)id.size();j++){
   int i=id[j];double z=cost(t[i])+cost(w[a]+w[b]-t[i]);
   if(z<best){best=z;v=i;}
  }
  if(v>=0){V B,C;separate(v,B,C);assign(a,B);assign(b,C);}
 }
};
extern "C" int balance(int n,int k,int L,int U,int m,const int*p,const int*edges,int*labels,int seed,int ms){
 Balance s;s.n=n;s.k=k;s.L=L;s.U=U;s.p=p;s.g.resize(n);s.D.resize(k);s.w.resize(k);s.r.seed(seed);
 for(auto a:{&s.lab,&s.t,&s.sz,&s.seen,&s.par})a->resize(n);
 for(int j=0;j<2*m;j+=2){int a=edges[j],b=edges[j+1];s.g[a].push_back(b);s.g[b].push_back(a);}
 V all(n);iota(all.begin(),all.end(),0);if(n<k||k<1)return -1;
 auto stop=Clock::now()+chrono::milliseconds(ms);double best=1e99;vector<V> keep;int bad=k;
 for(int loop=0;Clock::now()<stop;loop++){
  if(loop==0&&labels[0]>=0){
   for(int i:all){int a=labels[i];s.lab[i]=a;s.w[a]+=p[i];s.D[a].push_back(i);}
  }else if(keep.empty()||loop%10==0){if(!s.start(all,0,k))return -1;}
  else for(int j=0;j<k;j++)s.assign(j,keep[j]);
  int len=1000+250*k;
  double scale=(loop%3==0?.6:loop%3==1?.08:2.);
  for(int it=0;it<len;it++){
   if(it%128==0&&Clock::now()>stop)break;
   double z=0;int u=0;for(int v:s.w){z+=s.cost(v);u+=s.cost(v)>0;}
   if(z<best){best=z;keep=s.D;bad=u;if(!u){copy(s.lab.begin(),s.lab.end(),labels);return 0;}}
   s.step(scale*exp(-5.*it/len));
  }
 }
 if(!keep.empty())for(int a=0;a<k;a++)for(int i:keep[a])labels[i]=a;
 return bad;
}
