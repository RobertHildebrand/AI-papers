// Read a TIGER polygon shapefile on stdin. Cancel internal edges before joining rings.
// Binary inputs and outputs are little-endian. Coordinates in microdegrees.
#include <vector>
#include <cstdio>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <cassert>
using namespace std;
using P=uint64_t;
struct Edge{P a,b;int block;bool rev;};
struct Line{P a,b;};
template<class T> T get(const char *p){T t;memcpy(&t,p,sizeof t);return t;}
void readbytes(void *p,size_t n){if(fread(p,1,n,stdin)!=n)abort();}
int main(){
 int n,l;readbytes(&n,4);readbytes(&l,4);vector<int> v(n*l);readbytes(v.data(),4*n*l);
 char h[100];readbytes(h,100);assert(get<int>(h+32)==5);
 vector<char> r;vector<Edge> e;e.reserve(n*60);
 for(int i=0;i<n;++i){
  readbytes(h,8);int m=__builtin_bswap32(get<unsigned>(h+4))*2;r.resize(m);readbytes(r.data(),m);auto p=r.data();
  assert(get<int>(p)==5);int a=get<int>(p+36),b=get<int>(p+40);assert(m>=44+4*a+16*b);
  for(int j=0;j<a;j++){
   int f=get<int>(p+44+4*j),g=j+1<a?get<int>(p+48+4*j):b;
   P prev=0,first=0;
   for(int k=f;k<g;k++){
    auto q=p+44+4*a+16*k;
    P c=(P(uint32_t(llround(get<double>(q)*1e6)))<<32)|uint32_t(llround(get<double>(q+8)*1e6));
    if(k==f)first=c;else if(c!=prev)e.push_back({min(c,prev),max(c,prev),i,prev>c});
    prev=c;
   }
   assert(first==prev);
  }
 }
 assert(getchar()==EOF);
 sort(e.begin(),e.end(),[](auto x,auto y){return x.a==y.a?x.b<y.b:x.a<y.a;});
 vector<vector<vector<Line>>> m(l);
 for(int j=0;j<l;j++)m[j].resize(*max_element(v.begin()+j*n,v.begin()+(j+1)*n)+1);
 for(size_t i=0;i<e.size();i++){
  auto x=e[i];int other=-1;
  if(i+1<e.size()&&e[i+1].a==x.a&&e[i+1].b==x.b&&e[i+1].rev!=x.rev)other=e[++i].block;
  if(x.rev)swap(x.a,x.b);
  for(int j=0;j<l;j++){
   int u=v[n*j+x.block],w=other<0?-1:v[n*j+other];
   if(u==w)continue;
   m[j][u].push_back({x.a,x.b});if(w>=0)m[j][w].push_back({x.b,x.a});
  }
 }
 vector<Edge>().swap(e);
 for(auto &plan:m)for(auto &s:plan){
  sort(s.begin(),s.end(),[](auto x,auto y){return x.a<y.a;});
  vector<bool> used(s.size());
  for(size_t i=0;i<s.size();i++)if(!used[i]){
   vector<P> path;auto j=i;
   while(true){
    used[j]=true;path.push_back(s[j].a);auto c=s[j].b;
    if(c==path[0])break;
    j=lower_bound(s.begin(),s.end(),c,[](Line x,P y){return x.a<y;})-s.begin();
    while(j<s.size()&&used[j])j++;
    assert(j<s.size()&&s[j].a==c);
   }
   int len=path.size();fwrite(&len,4,1,stdout);fwrite(path.data(),8,len,stdout);
  }
  int z=0;fwrite(&z,4,1,stdout);
 }
}
