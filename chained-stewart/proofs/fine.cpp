#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
#include <atomic>
using namespace std;
#include "interval.h"
struct V{
 I x=0,y=0,z=0;
 V operator+(V b)const{return {x+b.x,y+b.y,z+b.z};}
 V operator-(V b)const{return {x-b.x,y-b.y,z-b.z};}
 V operator*(I a)const{return {x*a,y*a,z*a};}
 I dot(V b)const{return x*b.x+y*b.y+z*b.z;}
 I sq()const{return dot(*this);}
 I len()const{return sqrt(sq());}
 V cross(V b)const{return {y*b.z-z*b.y,z*b.x-x*b.z,x*b.y-y*b.x};}
};
V B[12]={{.150037,-.040202},{.150037,.040202},{-.040202,.150037},{-.109834,.109834},{-.109834,-.109834},{-.040202,-.150037}};
V T[12]={{.109834,-.109834},{.109834,.109834},{.040202,.150037},{-.150037,.040202},{-.150037,-.040202},{.040202,-.150037}};
V U[12],E[3]={{1,0,0},{0,1,0},{0,0,1}};
V odd(V a){return {(sqrt(I(3))*a.x-a.y)/2,(a.x+sqrt(I(3))*a.y)/2,a.z};}
struct Box{double l[6],h[6];};
struct Row{I b,a[6];};
int mass=5; I cap,cap2; bool joint;
int depth=225;
thread_local long long nodes[241],kin[241],forceN[241];
struct Q{
 V v; I inv;
 Q(V q):v(q),inv(1/(1+q.sq())){}
 V R(V a){return a+v.cross(a+v.cross(a))*(2*inv);}
 V D(int j,V a){return (E[j]+v.cross(E[j])) .cross(a)*(2*inv);}
};
I radius(Row r,double*w){I a=0;for(int k=0;k<6;k++)a+=abs(r.a[k])*pt(w[k]);return a;}
// Contract a box by necessary affine inequalities b + a.x >= 0
bool narrow(Row*rows,int n,double*l,double*h){
 for(int it=0;it<5;it++){
 bool change=false;
 for(int i=0;i<n;i++){
 auto&r=rows[i];double t=r.b.h,term[6];
 for(int k=0;k<6;k++){
 term[k]=(r.a[k]*I(l[k],h[k])).h;
 t=up(t+term[k]);
 }
 if(t<0)return false;
 for(int k=0;k<6;k++){
 I a=r.a[k];
 if(t>up(max(-a.l,a.h)*up(h[k]-l[k])))continue;
 if(a.l<=0&&a.h>=0)continue;
 // a*x >= term - t
 I v=pt(dn(term[k]-t))/a;
 if(a.l>0&&v.l>l[k]){l[k]=v.l;change=true;}
 if(a.h<0&&v.h<h[k]){h[k]=v.h;change=true;}
 if(l[k]>h[k])return false;
 }
 }
 if(!change)break;
 }
 return true;
}
void visit(Box box,int d){
 if(forceN[depth])return; nodes[d]++;
 double c[6],w[6],l[6],h[6];
 for(int k=0;k<6;k++){c[k]=(box.l[k]+box.h[k])/2;h[k]=w[k]=up(max(box.h[k]-c[k],c[k]-box.l[k]));l[k]=-w[k];}
 V p{c[0],c[1],c[2]},q{c[3],c[4],c[5]};
 Q rot(q);
 I P=V{w[0],w[1],w[2]}.len(),D=V{w[3],w[4],w[5]}.len();
 // relative unit quaternion vector is (delta + q cross delta)/sqrt((1+q^2)(1+q'^2))
 I err=(2+4*q.len()+2*D)*D*D;
 I L=P+.314*D;
 thread_local Row rows[80];int n=0;
 thread_local V leg[12],der[12][6]; V cg=p*14.47;
 for(int k=0;k<3;k++){
 V r=rot.R(E[k]);Row a{r.dot(E[k])-.5+err};
 for(int j=0;j<3;j++)a.a[j+3]=rot.D(j,r).dot(E[k]);
 if((a.b+radius(a,w)).h<-1e-10)return;
 rows[n++]=a;
 }
 for(int i=0;i<12;i++){
 double s=i<6?1:-1;V r=rot.R(i<6?T[i]:B[i]);
 V u=leg[i]=i<6?p+r-B[i]:V{0,0,.65}+T[i]-p-r;
 I len=u.len();
 if((len+L).h<.3804399999||(len-L).l>.580434001)return;
 for(int j=0;j<3;j++){der[i][j]=E[j]*s;der[i][j+3]=rot.D(j,r)*s;}
 Row a{u.sq()-I(.38044)*.38044+L*L+2*len*.157*err};
 for(int k=0;k<6;k++)a.a[k]=2*u.dot(der[i][k]);
 I rad=radius(a,w);
 if((a.b+rad).h< -1e-10)return;
 rows[n++]=a;
 a.b=I(.580434)*.580434-u.sq()+2*len*.157*err;
 if((a.b+rad).h< -1e-10)return;
 for(I&v:a.a)v=-v;
 rows[n++]=a;
 V dir=len.l>1e-6?u*(1/len):V{};
 if(i>=6)cg=cg+(p+r)*.2+T[i]*.15+dir*.0103;
 for(int f=0;f<2;f++){
 V m=f?rot.R(U[i]):U[i];
 V v=m-dir*.57357643635;
 // (R U).(fixed + R a) expands exactly
 V fixed=u-r*s;
 Row b{u.dot(v)+(f?2*D*P:I(0))+err*(f?fixed.len()+.157*.57358:.157*v.len())};
 for(int k=0;k<6;k++)b.a[k]=v.dot(der[i][k])+(f&&k>=3?rot.D(k-3,m).dot(u):0);
 if((b.b+radius(b,w)).h<-1e-10)return;
 rows[n++]=b;
 }
 }
 if(!narrow(rows,n,l,h))return;
 kin[d]++;
 // FORCE
 if(d>=20&&L.h<.17){
 thread_local double a[6][12];memset(a,0,sizeof a);
 for(int i=0;i<6;i++){
 V m=B[i].cross(leg[i]);double v[]={m.x.mid(),m.y.mid(),m.z.mid(),leg[i].x.mid(),leg[i].y.mid(),leg[i].z.mid()};
 for(int k=0;k<6;k++)a[k][i]=v[k];a[i][i+6]=1;
 }
 for(int i=0;i<6;i++){
 int j=i;for(int k=i+1;k<6;k++)if(abs(a[k][i])>abs(a[j][i]))j=k;
 if(abs(a[j][i])<1e-9)goto split;
 swap(a[i],a[j]);double inv=1/a[i][i];for(double&z:a[i])z*=inv;
 for(int k=0;k<6;k++)if(k!=i){double t=a[k][i];for(int z=i;z<12;z++)a[k][z]-=t*a[i][z];}
 }
 // An optional second threshold enforces simultaneous feasibility at 0 and 10 kg.
 for(int scenario=0;scenario<(joint?2:1);scenario++){
 I cap=scenario?cap2 : ::cap;
 int mass=scenario?10 : ::mass;
 double lo[6],hi[6];thread_local I lim[6],dc[6],dr[6][6],da[6][6][6],db[6][6],F[6],er[6],fgrad[6][6];
 for(int i=0;i<6;i++){
 dc[i]=leg[i].len();
 for(int k=0;k<6;k++)dr[i][k]=der[i][k].dot(leg[i])/dc[i];
 lim[i]=hi[i]=(cap/pt(max(.38044-1e-12,(dc[i]-L).l))).h;lo[i]=-hi[i];
 V m{a[i][6],a[i][7],a[i][8]},v{a[i][9],a[i][10],a[i][11]};
 if((m.len()+v.len()).h>1e5)goto split;
 V r=V{0,0,-9.81}.cross(m);
 F[i]=r.dot(cg)-v.z*9.81*(I(23.805)+mass);
 er[i]=r.len()*(I(.2)*6*.157*err+.1236*L/.38044);
 for(int k=0;k<6;k++){
 V g=k<3?E[k]*14.47:V{};
 for(int j=6;j<12;j++)g=g-der[j][k]*.2;
 fgrad[i][k]=r.dot(g);
 }
 for(int j=0;j<6;j++){
 V y=v+m.cross(B[j]);
 db[i][j]=abs(y.dot(leg[j])-(i==j))+y.len()*.157*err;
 for(int k=0;k<6;k++)da[i][j][k]=y.dot(der[j][k]);
 }
 }
 for(int it=0;it<7;it++){
 bool changed=false;
 for(int i=0;i<6;i++){
 Row r{F[i]};for(int k=0;k<6;k++)r.a[k]=fgrad[i][k];
 I error=er[i];
 for(int j=0;j<6;j++){
 I mid=(pt(lo[j])+pt(hi[j]))*.5,width=(pt(hi[j])-pt(lo[j]))*.5,rad=0;
 for(int k=0;k<6;k++){r.a[k]-=mid*da[i][j][k];rad+=abs(da[i][j][k])*w[k];}
 error+=db[i][j]*lim[j]+width*rad;
 }
 I range=r.b;
 for(int k=0;k<6;k++)range+=r.a[k]*I(l[k],h[k]);
 double minv=dn(range.l-error.h),maxv=up(range.h+error.h);
 if(minv>hi[i]||maxv<lo[i])return;
 if(minv>lo[i]+.01){lo[i]=minv;changed=true;}
 if(maxv<hi[i]-.01){hi[i]=maxv;changed=true;}
 if(it==6){
 I extra=cap*(.157*err/(dc[i]*dc[i])+L*L/(dc[i]*dc[i]*.38044));
 for(double s:{-1.,1.}){
 Row b{cap/dc[i]+extra+error+s*r.b};
 for(int k=0;k<6;k++)b.a[k]=s*r.a[k]-cap*dr[i][k]/(dc[i]*dc[i]);
 rows[n++]=b;
 }
 }
 }
 if(!changed&&it<5)it=5;
 }
 if(!narrow(rows,n,l,h))return;
 }
 }
 split:
 forceN[d]++;
 if(d>=depth)return;
 int j=0;double mx=0;
 for(int k=0;k<6;k++){
 box.l[k]=dn(c[k]+l[k]);box.h[k]=up(c[k]+h[k]);
 double size=(h[k]-l[k])*(k<3?1:.31);
 if(size>mx)mx=size,j=k;
 }
 double mid=(box.l[j]+box.h[j])/2;
 Box b=box;b.h[j]=mid;box.l[j]=mid;visit(b,d+1);visit(box,d+1);
}
int main(int argc,char**argv){
 assert(argc==3||argc==4); joint=argc==4;
 mass=atoi(argv[1]);assert(mass>=0&&mass<=100);
 int milli=atoi(argv[2]);assert(milli>0&&milli<=100000000);
 cap=I(milli)/100000;
 printf("kg %d, threshold %d units of 1e-5 N\n",mass,milli);
 if(joint){assert(mass==0);int x=atoi(argv[3]);assert(x>0&&x<=100000000);cap2=I(x)/100000;printf("and kg 10, threshold %d units of 1e-5 N\n",x);}
 for(int i=0;i<6;i++){B[i].z=.016637;T[i].z=-.016637;B[i+6]=odd(B[i]);T[i+6]=odd(T[i]);}
 for(int i=0;i<12;i++){V a=T[i]-B[i]+V{0,0,.5069351};U[i]=a*(1/a.len());}
 Box root={{-.62,-.62,0,-.64,-.64,-.64},{.62,.62,.651,.64,.64,.64}};
 atomic<int> next(0);atomic<long long> cnt(0),live(0);
 vector<thread> threads;
 for(int worker=0;worker<8;worker++)threads.emplace_back([&](){
 for(;;){
 int k=next++;if(k>=1024)break;
 Box b=root;
 for(int j:{0,1,2,3,4,5,0,1,2,3}){
 double t=(b.l[j]+b.h[j])/2;
 if(k&1)b.l[j]=t;else b.h[j]=t;k>>=1;
 }
 visit(b,10);
 if(forceN[depth])break;
 }
 for(int j=0;j<=depth;j++)cnt+=nodes[j];live+=forceN[depth];
 });
 for(auto&t:threads)t.join();
 printf("nodes %lld, unresolved %lld, %s\n",cnt.load(),live.load(),live?"INCONCLUSIVE":"EXCLUDED");
 return live?1:0;

}
