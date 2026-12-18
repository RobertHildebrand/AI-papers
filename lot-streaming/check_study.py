"""Additional test of the four C API builders with the benchmark half-lot cap."""
import subprocess
from fractions import Fraction as F
from itertools import product
from math import lcm
from check import brute
def check():
    cases=0
    for U,m,p,t in product([2,4,6],[2,3],map(F,['1/5','1','5']),map(F,['1/5','1','5'])):
        D=lcm(p.denominator,t.denominator)
        opt=brute(U,m,p,t,U//2)*D
        for name in 'SABC':
            cmd=['./gurobi_study',name,*map(str,[U,m,D,int(p*D),int(t*D),10])]
            result=subprocess.check_output(cmd,text=True).strip().splitlines()[-1].split(',')
            if result[0]!='2' or any(abs(float(x)-opt)>.01 for x in result[4:7]):
                raise AssertionError((cmd,result,opt))
        cases+=1
    print('Each Gurobi formulation matched exhaustive enumeration on',cases,'instances.')
if __name__=='__main__':check()
