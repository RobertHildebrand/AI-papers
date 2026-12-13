from itertools import product
from math import prod
tests=0
for d in range(1,5):
    for t in range(2,9):
        for s in (0,1,t,t+1):
            for b in range(min(s,t)+1):
                count=0
                for x in product(range(t),repeat=d):
                    low=sum(i*(i-1)//2 for i in x)
                    high=1+s+sum((t-2)*i-i*(i-1)//2 for i in x)-max(0,b-x[0])
                    if low>=high: raise ValueError('empty column')
                    count+=high-low-1
                expected=t**d*d*(t-1)*(t-2)//6+s*t**d-t**(d-1)*(b*(b+1)//2)
                if count!=expected: raise ValueError((d,t,s,b,count,expected))
                tests+=1
print(tests, 'column counts verified')
