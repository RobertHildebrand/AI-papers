"""Three fresh search seeds crossed with four sets of three fresh county shuffles."""
import random
SEEDS=(4698811, 2250685, 1196399)
GROUPS=((7502342, 9839030, 3733946), (8165223, 8374275, 5092239), (3884812, 8253340, 3290773), (4050928, 2618546, 2692405))
def permutation(n,group,attempt):
 seen=[]
 for key in GROUPS[group][:attempt+1]:
  rng=random.Random(key)
  while True:
   p=list(range(n));rng.shuffle(p)
   if p not in seen and p!=list(range(n)):break
   if n<=2:break
  seen.append(p)
 return p

# Independent, reproducible draws per search seed and shuffle schedule.
def search_seed(base,group,attempt):
 if attempt==0:return base
 rng=random.Random(f'dual40/{base}/{group}')
 return rng.sample(range(100000,1000000000),2)[attempt-1]
