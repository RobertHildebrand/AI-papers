// Two nonadjacent divided counties, each touching two districts. The driver
// checks that a common district is impossible. Each anchor and both its
// districts therefore form one connected group with population in [2L,2U].
#include <algorithm>
#include <vector>
#include <iostream>
#include <unordered_set>
#include <cstdint>
#include <cstdlib>
using namespace std;
using M=__uint128_t;
int n,L,U,W[126];M H[126],D;
int ix(M x){return uint64_t(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int sizeM(M x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
M bit(int i){return M(1)<<i;}
#define EACH(i,v) for(M z##i=(v),i;z##i&&((i=ix(z##i)),true);z##i&=z##i-1)
struct Hash{size_t operator()(M v)const{return uint64_t(v)*10295232819215947ULL+(v>>64);}};
unordered_set<M,Hash> memo;
uint64_t calls=0;
vector<M> by[126];
int steps;
void make(int a,M R,M A,M F,M ban,int p,int q){
 if(++steps>((D&bit(a))?15000000:150000))throw 0;
 if(p>=L*q)by[a].push_back(A);
 while(F){
   int i=ix(F);M t=bit(i);F^=t;ban|=t;
   if(p+W[i]<=U*q)make(a,R,A|t,F|(H[i]&R&~ban),ban,p+W[i],q);
 }
}
M pre;
void init(){
 M R=bit(n)-1;
 for(int i=0;i<n;i++){
  steps=0;
  try{make(i,R,bit(i),H[i]&~D,D|bit(i),W[i],1+bool(D&bit(i)));pre|=bit(i);}
  catch(int){by[i].clear();}
 }
 EACH(i,pre&D)for(M t:by[i]){EACH(j,t&~D)by[j].push_back(t);}
 if((pre&D)!=D){cerr<<"too many"<<endl;exit(2);}

}

bool rec(M R);
bool grow(M R,M A,M F,M ban,int p,int q){
 if(p>=L*q&&rec(R^A))return true;
 while(F){
   int i=ix(F);M t=bit(i);F^=t;ban|=t;
   if(p+W[i]<=U*q&&grow(R,A|t,F|(H[i]&R&~ban),ban,p+W[i],q))return true;
 }
 return false;
}
bool rec(M R){
 if(!R)return true;
 if(memo.count(R))return false;
 ++calls;
 // A component has a unique possible district count because k(U-L)<L.
 M smallest=R;
 for(M rest=R;rest;){
   M C=0,Q=rest&-rest;int p=0;
   while(Q){
     int i=ix(Q);C|=bit(i);rest^=bit(i);Q^=bit(i);
     p+=W[i];Q|=H[i]&rest;
   }
   if(p/U+(p%U!=0)>p/L||p/L<2*sizeM(C&D))return false;
   if(sizeM(C)<sizeM(smallest))smallest=C;
 }
 if(smallest!=R)return rec(smallest)&&rec(R^smallest);
 int a=-1,best=20000000;
 if(R&pre){
   EACH(i,R&pre){
     int s=0;
     for(M t:by[i])if(!(t&~R)&&++s>=best)break;
     if(!s)return false;
     if(s<best)a=i,best=s;
   }
   if(a<0)abort();
   for(M t:by[a])if(!(t&~R)&&rec(R^t))return true;
   if(memo.size()<3000000)memo.insert(R);
   return false;
 }
 // Both anchor lists are complete. Only pure groups can remain here.
 if(R&D)abort();
 EACH(i,R)if(-W[i]<best)best=-W[i],a=i;
 bool ans=grow(R,bit(a),H[a]&R,bit(a),W[a],1);
 if(!ans&&memo.size()<3000000)memo.insert(R);
 return ans;
}
int main(){
 int m,a,b;
 cin>>n>>m>>L>>U>>a>>b;
 if(!cin||n>125||n<=0||a<0||b<0||max(a,b)>=n||a==b)return 2;
 D=bit(a)|bit(b);
 for(int i=0;i<n;i++)cin>>W[i];
 while(m--){int i,j;cin>>i>>j;if(!cin||min(i,j)<0||max(i,j)>=n)return 2;H[i]|=bit(j);H[j]|=bit(i);}
 if(!cin)return 2;
 init();bool ans=rec(bit(n)-1);
 cout<<(ans?"open":"excluded")<<" "<<calls<<endl;
}
