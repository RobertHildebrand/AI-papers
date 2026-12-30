#include <algorithm>
#include <iostream>
#include <vector>
#include <random>
#include <ctime>
using namespace std;
using M=unsigned __int128;
int n,L,U,p[128],id[128],ranker[128];M e[128],part[129];
int first(M s){return (uint64_t)s?__builtin_ctzll(s):64+__builtin_ctzll(s>>64);}
M bit(int i){return M(1)<<i;}
M nbr(M s){M b=0;for(;s;s&=s-1)b|=e[first(s)];return b;}
M comp(M s){M t=s&-s,a=t;while(a){a=nbr(a)&s&~t;t|=a;}return t;}
int sum(M s){int w=0;for(;s;s&=s-1)w+=p[first(s)];return w;}
int countb(M s){return __builtin_popcountll(s)+__builtin_popcountll(s>>64);}
mt19937 rng;
long long calls=0;double seconds;int best=130,limit=60000;
struct opt{int w;M a;};
bool search(M s,int left,int total){
 if(left<best){best=left;cerr<<best<<" "<<calls<<endl;}
 if(left==1){part[1]=s;return total>=L&&total<=U;}
 int lo=max(L,total-(left-1)*U),hi=min(U,total-(left-1)*L);
 vector<pair<int,int>> anchors;
 for(M t=s;t;t&=t-1){
   int i=first(t);M ad=e[i]&s;int w=p[i];if(!ad&&w<lo)return false;
   for(M b=ad;b;b&=b-1)if(p[first(b)]+w>hi)ad^=b&-b;
   if(!ad&&w<lo)return false;
   anchors.emplace_back(-(w+120000*(4-min(4,countb(ad)))),i);
 }
 sort(anchors.begin(),anchors.end());
 vector<opt> choices;int few=10000000;
 for(int j=0;j<min(7,int(anchors.size()));j++){
   int a=anchors[j].second;vector<opt> cand;int tries=0;
   auto grow=[&](auto &&rec,M d,M f,M off,int w)->void{
    tries++;if((++calls&1048575)==0&&clock()>CLOCKS_PER_SEC*seconds)exit(2);
    if(w>=lo&&w<=hi&&comp(s^d)==(s^d))cand.push_back({w,d});
    while(f&&tries<limit&&int(cand.size())<few){
       int i=first(f);M b=bit(i);f^=b;
       if(w+p[i]<=hi)rec(rec,d|b,f|(e[i]&s&~(d|off)),off,w+p[i]);
       off|=b;
    }
   };
   grow(grow,bit(a),e[a]&s,0,p[a]);
   if(tries<limit&&cand.empty())return false;
   if(!cand.empty()&&(int(cand.size())<few||choices.empty())){
      few=tries>=limit?1000000:cand.size();choices=std::move(cand);
   }
   if(few<=2)break;
 }
 shuffle(choices.begin(),choices.end(),rng);
 for(auto x:choices)if(search(s^x.a,left-1,total-x.w)){part[left]=x.a;return true;}
 return false;
}
int main(int argc,char**argv){
 int k;cin>>n>>L>>U>>k; rng.seed(atoi(argv[1]));seconds=atof(argv[2]);limit=atoi(argv[3]);
 if(n>127||n<1)return 3;
 for(int i=0;i<n;i++){int t;cin>>p[i]>>t;while(t--){int j;cin>>j;e[i]|=bit(j);}}
 M s=bit(n)-1;if(search(s,k,sum(s)))for(int i=1;i<=k;i++){
 for(M m=part[i];m;m&=m-1)cout<<first(m)<<" ";cout<<endl;
 }
}
