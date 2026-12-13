// Orthographic finite-cylinder / sphere ray intersections in camera space.
#include <cmath>
#include <algorithm>
#include <vector>
using namespace std;
struct V{
 double x,y,z;
 V operator+(V v)const{return {x+v.x,y+v.y,z+v.z};}
 V operator-(V v)const{return {x-v.x,y-v.y,z-v.z};}
 V operator*(double s)const{return {s*x,s*y,s*z};}
 double dot(V v)const{return x*v.x+y*v.y+z*v.z;}
 double sq()const{return dot(*this);}
};
extern "C" void render(int w,int h,unsigned char* img,int n,double* data){
 vector<float> depth(w*h,-1e7);
 V light={-.53,-.66,.53}, halfvec={-.305,-.38,.873};
 for(int i=0;i<n;i++,data+=11){
  V a{data[0],data[1],data[2]},b{data[3],data[4],data[5]};
  double r=data[6],len=sqrt((b-a).sq());
  bool sphere=len<1e-8;
  V u=sphere?V{}:(b-a)*(1/len);
  double A=1-u.z*u.z;
  for(int y=max(0,(int)floor(min(a.y,b.y)-r));y<min(h,(int)ceil(max(a.y,b.y)+r)+1);y++)
  for(int x=max(0,(int)floor(min(a.x,b.x)-r));x<min(w,(int)ceil(max(a.x,b.x)+r)+1);x++){
   int k=y*w+x;
   V d{x-a.x,y-a.y,0},norm;
   double q=d.dot(u),C=d.sq()-q*q-r*r,D=q*q*u.z*u.z-A*C;
   if(D<0)continue;
   double z=-1e9;
   if(A>1e-10){
    double t=(q*u.z+sqrt(D))/A;
    double axis=q+t*u.z;
    if(sphere||(axis>=0&&axis<=len)){z=t;norm=(V{d.x,d.y,t}-u*axis)*(1/r);}
   }
   if(abs(u.z)>1e-9){
    double f=u.z>0?len:0,t=(f-q)/u.z;
    if(t>z&&(V{d.x,d.y,t}-u*f).sq()<=r*r){z=t;norm=u*(u.z>0?1:-1);}
   }
   if(z+a.z<=depth[k])continue;
   depth[k]=z+a.z;
   double refl=max(0.,norm.dot(halfvec)),edge=1-clamp(norm.z,0.,1.);
   double brightness=.58+.48*max(0.,norm.dot(light))+.22*max(0.,-norm.y)+.10*max(0.,norm.x);
   double white=pow(refl,32)*data[10]+38*edge*edge;
   for(int c=0;c<3;c++)img[3*k+c]=(unsigned char)min(255.,brightness*data[7+c]+white);
  }
 }
}
