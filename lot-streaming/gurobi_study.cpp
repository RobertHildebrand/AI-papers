// Gurobi C API. Inputs: model, U, m, D, a, b, time limit. No oracle or start.
#include "gurobi_c.h"
#include <vector>
#include <iostream>
#include <chrono>
#include <cmath>
#include <algorithm>
#include <iomanip>
#include <stdexcept>
using namespace std;
using Clock=chrono::steady_clock;
static GRBenv *env;
static GRBmodel *model;
void check(int e){ if(e) throw runtime_error(GRBgeterrormsg(env)); }
double hit=-1;
int callback(GRBmodel*,void* data,int where,void*){
  if(hit>=0 || (where!=GRB_CB_MIP && where!=GRB_CB_MIPSOL)) return 0;
  double ub,lb,sec;
  bool mip=where==GRB_CB_MIP;
  if(GRBcbget(data,where,mip?GRB_CB_MIP_OBJBST:GRB_CB_MIPSOL_OBJBST,&ub) ||
     GRBcbget(data,where,mip?GRB_CB_MIP_OBJBND:GRB_CB_MIPSOL_OBJBND,&lb) ||
     GRBcbget(data,where,GRB_CB_RUNTIME,&sec)) return 1;
  if(ub>0 && ub<1e90 && fabs(ub-lb)<=.001*ub) hit=sec;
  return 0;
}
int countVar=0;
int vars(int n,char type,double upper=GRB_INFINITY,double obj=0){
  vector<char> types(n,type);
  vector<double> bounds(n,upper),cost(n,obj);
  check(GRBaddvars(model,n,0,nullptr,nullptr,nullptr,cost.data(),nullptr,bounds.data(),types.data(),nullptr));
  int start=countVar; countVar+=n; return start;
}
struct Row {
  vector<int> col; vector<double> val;
  Row& put(int j,double c=1){col.push_back(j);val.push_back(c);return *this;}
  void end(char sense='=',double rhs=0){
    check(GRBaddconstr(model,(int)col.size(),col.data(),val.data(),sense,rhs,nullptr));
  }
};
double attr(const char* key){double x;check(GRBgetdblattr(model,key,&x));return x;}
int iattr(const char* key){int x;check(GRBgetintattr(model,key,&x));return x;}
int main(int argc,char** argv) try {
  if(argc!=8) return 1;
  char type=argv[1][0];
  int U=stoi(argv[2]),m=stoi(argv[3]),D=stoi(argv[4]),a=stoi(argv[5]),b=stoi(argv[6]),K=U/2;
  bool orig=type=='S',indexed=type=='C',tail=indexed||type=='B';
  check(GRBemptyenv(&env));check(GRBsetintparam(env,"OutputFlag",0));check(GRBstartenv(env));
  check(GRBsetintparam(env,"Threads",2));check(GRBsetdblparam(env,"TimeLimit",stod(argv[7])));
  check(GRBsetdblparam(env,"MIPGap",0));check(GRBsetdblparam(env,"MIPGapAbs",0));
  auto start=Clock::now();
  check(GRBnewmodel(env,&model,"lot",0,nullptr,nullptr,nullptr,nullptr,nullptr));
  // Integer ticks for all models. SSC keeps continuous time variables.
  int M=vars(1,orig?'C':'I',orig?GRB_INFINITY:D*U+b+a*U,1);
  int v=vars(K,indexed?'C':'B',1),s=vars(K,indexed?'C':'I',U);
  int A=vars(K,'C'),L=vars(K*m,'C');
  int x=indexed?-1:vars(K*m,'B',1),z=orig?-1:vars(K*m,'C');
  int w=indexed?vars(K*m*U,'B',1):-1;
  Row total;
  for(int i=0;i<K;i++){
    total.put(s+i);
    if(i)Row().put(v+i).put(v+i-1,-1).end('<');
    else if(orig)Row().put(v).end('=',1);
    Row arrival; arrival.put(A+i).put(s+i,-D).put(v+i,-b);
    if(i)arrival.put(A+i-1,-1);
    arrival.end(orig&&i?'>':'=');
    Row assign,items;
    if(!orig)assign.put(v+i,-1);
    if(!indexed){
      Row().put(s+i).put(v+i,-U).end('<');
      if(!orig)Row().put(s+i).put(v+i,-1).end('>');
    }
    for(int j=0;j<m;j++){
      int r=i*m+j;
      if(indexed){
        Row quantity; quantity.put(z+r,-1);
        for(int q=1;q<=U;q++){int h=w+r*U+q-1;assign.put(h);quantity.put(h,q);}
        quantity.end();
      }else assign.put(x+r);
      if(!orig){
        items.put(z+r);
        if(!indexed)Row().put(z+r).put(x+r,-U).end('<');
        if(type=='B')Row().put(z+r).put(x+r,-1).end('>');
      }
      if(tail){
        Row load;load.put(L+r).put(z+r,-1);
        if(i+1<K)load.put(L+r+m,-1);
        load.end();
        Row().put(M).put(A+i,-1).put(L+r,-a).end('>');
      }else{
        int H=orig?a*U:D*U+(i+1)*b;
        Row().put(L+r).put(A+i,-1).put(orig?s+i:z+r,-a).put(x+r,-H).end('>',-H);
        if(orig && i){
          Row().put(L+r).put(L+r-m,-1).put(s+i,-a).put(x+r,-H).end('>',-H);
          Row().put(L+r).put(L+r-m,-1).end('>');
        }else if(!orig){
          Row prev;prev.put(L+r).put(z+r,-a);
          if(i)prev.put(L+r-m,-1);
          prev.end('>');
        }
        if(i==K-1)Row().put(M).put(L+r,-1).end('>');
      }
    }
    assign.end('=',orig?1:0);
    if(!orig)items.put(s+i,-1).end();
  }
  total.end('=',U);
  if(orig)for(int j=1;j<m;j++){
    Row order;
    for(int i=0;i<K;i++)order.put(x+i*m+j).put(x+i*m+j-1,-1);
    order.end('<');
  }
  check(GRBupdatemodel(model));check(GRBsetcallbackfunc(model,callback,nullptr));
  double build=chrono::duration<double>(Clock::now()-start).count();
  check(GRBoptimize(model));
  double sec=attr("Runtime"),lb=attr("ObjBound");
  int status=iattr("Status"),n=iattr("SolCount");
  double ub=n?attr("ObjVal"):GRB_INFINITY;
  if(n && hit<0 && fabs(ub-lb)<=.001*ub)hit=sec;
  // Replay final incumbent independently in ticks, dropping unused slots.
  int sim=-1;
  if(n){
    vector<double> sol(countVar);check(GRBgetdblattrarray(model,"X",0,countVar,sol.data()));
    vector<int> free(m);
    int t=0,sum=0;
    for(int i=0;i<K;i++){
      int q=lround(sol[s+i]);if(!q)continue;
      int machine=-1;
      for(int j=0;j<m;j++)if(sol[(orig?x:z)+i*m+j]>.5)machine=j;
      if(machine<0)throw runtime_error("assignment");
      sum+=q;t+=D*q+b;free[machine]=max(t,free[machine])+a*q;
    }
    sim=*max_element(free.begin(),free.end());
    if(sum!=U || sim>ub+0.01)throw runtime_error("replay");
  }
  cout<<setprecision(12)<<status<<','<<build<<','<<sec<<','<<hit<<','<<ub<<','<<lb<<','<<sim<<','<<attr("NodeCount")<<','<<countVar<<','<<iattr("NumConstrs")<<'\n';
  GRBfreemodel(model);GRBfreeenv(env);return 0;
}catch(exception& e){cerr<<e.what()<<endl;return 2;}
