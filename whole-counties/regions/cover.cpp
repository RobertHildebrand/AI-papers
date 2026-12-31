#include <cstdint>
#include <algorithm>
#include <vector>
#include <iostream>
#include <unordered_set>
using namespace std;
using M=__uint128_t;
istream& operator>>(istream& in,M& v){string s;in>>s;v=0;for(auto c:s)v=v*10+c-'0';return in;}
ostream& operator<<(ostream& out,M v){if(v>=10)out<<(v/10);return out<<int(v%10);}
int ix(M a){return uint64_t(a)?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
struct Hash{size_t operator()(M v)const{return uint64_t(v)*10295232819215947ULL+(v>>64);}};
struct T{M v;int p;};
vector<T> pool[105],track;vector<int> order;
unordered_set<M,Hash> fail;
long visits=0;
bool dfs(M v,int w){
 if(!v){
  if(w==0)return true;
  return false;
 }
 M key=v|(M(w)<<105); ++visits;if(fail.count(key))return false;
 int cnt=10000000,choice=-1;
 for(int j:order)if(v&(M(1)<<j)){
  int c=0;
  for(auto g:pool[j]){
   if(g.p>w)break;
   if((g.v&v)==g.v&&++c>=cnt)break;
  }
  if(!c)return false;
  if(c<cnt)cnt=c,choice=j;
  if(cnt<=1||pool[j].size()>1000)break;
 }
 for(auto g:pool[choice]){
  if(g.p>w)break;
  if((g.v&v)==g.v&&dfs(v^g.v,w-g.p)){track.push_back(g);return true;}

 }
 fail.insert(key);return false;
}
int main(){
 int n,w;cin>>n>>w;
 for(T t;cin>>t.v>>t.p;){
  for(M z=t.v;z;z&=z-1)pool[ix(z)].push_back(t);
 }
 for(auto &p:pool)sort(p.begin(),p.end(),[](auto a,auto b){return a.p<b.p;});
 for(int j=0;j<105;++j)order.push_back(j);
 sort(order.begin(),order.end(),[](int i,int j){return pool[i].size()<pool[j].size();});
 for(int j:order)if(pool[j].size()<4)cerr<<j<<":"<<pool[j].size()<<" ";
 if(dfs((M(1)<<105)-1,w))for(auto t:track)cout<<t.v<<" "<<t.p<<" ";
 cerr<<visits<<" states "<<fail.size()<<endl;
}
