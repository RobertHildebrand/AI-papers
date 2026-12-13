#include <cassert>
#include <cstdint>
#include <cstring>
#include <limits>
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
#ifdef __FAST_MATH__
#error Disable fast math
#endif
#ifdef NDEBUG
#error Assertions required
#endif
inline double up(double x){
 assert(std::isfinite(x));
 if(x==0)return std::numeric_limits<double>::denorm_min();
 uint64_t u; memcpy(&u,&x,8); u+=x>0?1:-1; memcpy(&x,&u,8);return x;
}
inline double dn(double x){return -up(-x);}
struct I{
 double l,h;
 I():l(0),h(0){}
 I(int v):l(v),h(v){}
 // Enclose decimal literals by adjacent doubles
 I(double v):l(dn(v)),h(up(v)){}
 I(double a,double b):l(a),h(b){assert(a<=b);}
 double mid()const{return .5*(l+h);}
};
I pt(double v){return {v,v};}
I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}
I operator-(I a){return {-a.h,-a.l};}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
 double x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,t=a.h*b.h;
 return {dn(min(min(x,y),min(z,t))),up(max(max(x,y),max(z,t)))};
}
I operator/(I a,I b){assert(b.l>0||b.h<0);return a*I(dn(1/b.h),up(1/b.l));}
I abs(I a){return {0,max(-a.l,a.h)};}
I sqrt(I a){assert(a.h>=0);return {max(0.,dn(sqrt(max(0.,a.l)))),up(sqrt(a.h))};}
I& operator+=(I&a,I b){return a=a+b;}
I& operator-=(I&a,I b){return a=a-b;}
