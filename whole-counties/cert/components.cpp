// Exhaust connected incidence components with fixed numbers of county contacts.
#include <iostream>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
using namespace std;
using M=uint64_t;
int n,L,U,w[60],d[60],r[60],id[60],ord[60];M G[60],D;
uint64_t nodes,rows;
int ix(M x){return __builtin_ctzll(x);}
#define EACH(i,v) for(M h##i=(v),i; h##i&&((i=ix(h##i)),true);h##i&=h##i-1)
M flood(M a,M R){M F=a;while(F){M t=0;EACH(i,F)t|=G[i];F=t&R&~a;a|=F;}return a;}
int pop(M A){int p=0;EACH(i,A)p+=w[i];return p;}
int low(int p){return (p+U-1)/U;}
unordered_set<M> bad[61];
bool rec(M R,int k);
bool grow(M R,int k,M A,M F,M ban,int p,int b,int m,int neg){
 ++rows;
 // b is the sum of d_i-1 on A. Each still eligible vertex can improve
 // the population test by at most max(0,(d_i-1)U-w_i).
 if(p>(1+b)*U+neg)return false;
 for(int q=max(m,low(p));q<=min({p/L,1+b,k});q++)
  if(rec(R^A,k-q))return true;
 while(F){
  int j=ix(F);M t=M(1)<<j;F^=t;ban|=t;
  if(grow(R,k,A|t,F|(G[j]&R&~ban),ban,p+w[j],b+d[j]-1,max(m,d[j]),neg-max(0,(d[j]-1)*U-w[j])))return true;
  neg-=max(0,(d[j]-1)*U-w[j]);
 }
 return false;
}
bool rec(M R,int k){
 if(!R)return !k;
 if(k<=0||bad[k].count(R))return false;
 ++nodes;
 int p=pop(R);
 if(k<low(p)||k>p/L)return false;
 int a=-1;for(int j=0;j<n;j++)if(R>>ord[j]&1){a=ord[j];break;}
 M t=M(1)<<a,A=flood(t,R);
 // No district can cross between disconnected remaining pieces.
 if(A!=R){
  int s=pop(A);
  for(int q=low(s);q<=min(k,s/L);q++)if(rec(A,q)&&rec(R^A,k-q))return true;
 }else{
  int neg=0;EACH(i,(R^t)&D)neg+=max(0,(d[i]-1)*U-w[i]);
  if(grow(R,k,t,G[a]&R,t,w[a],d[a]-1,d[a],neg))return true;
 }
 if(bad[k].size()<1000000)bad[k].insert(R);
 return false;
}
int main(){
 int k,m;
 cin>>n>>k>>L>>U>>m;
 if(n<1||n>60||k<1||k>60||L<=0||U<L||U>5000000)return 2;
 for(int i=0;i<n;i++){
  cin>>w[i]>>d[i];if(w[i]<=0||d[i]<1||d[i]>k)return 2;
  if(d[i]>1)D|=M(1)<<i;
  r[i]=max(0,w[i]-(d[i]-1)*U);ord[i]=i;
 }
 while(m--){int i,j;cin>>i>>j;if(!cin||min(i,j)<0||max(i,j)>=n)return 2;
 if(r[i]+r[j]<=U){G[i]|=M(1)<<j;G[j]|=M(1)<<i;}}
 sort(ord,ord+n,[](int i,int j){return r[i]!=r[j]?r[i]>r[j]:i<j;});
 bool ans=rec((M(1)<<n)-1,k);
 cout<<(ans?"open":"excluded")<<" "<<nodes<<" "<<rows<<endl;
}
