"""Run from four after compiling the contact kernel and providing block data."""
import sys
sys.path.insert(0,".")
exec(open('neigh.py').read().split('def search')[0])
exec('def liftinit(i,seed,seconds):'+open('core.py').read().split('def batch(i,seed,seconds):')[1].split(' sets=list')[0].replace('global start','global lift,base,start')+'\n')
liftinit(0,701,500)
# The ranking step drew one variate for each retained candidate.
for _ in range(808):rng.random()
groups=[([18, 35], 16), ([0, 49, 54], 3), ([23, 34, 42], 3), ([12, 29, 32, 36], 12), ([10, 22, 27, 48, 52], 1), ([6, 20, 37, 38, 40, 43, 47], 6), ([8, 17, 24, 28, 30, 31, 45], 1), ([3, 5, 7, 11, 16, 44, 46, 51], 1), ([9, 14, 15, 26, 39, 41, 53, 55], 6), ([1, 2, 4, 13, 19, 21, 25, 33, 50, 56, 57], 3)]
assert sorted(i for C,q in groups for i in C)==list(range(len(W)))
assert sum(q for C,q in groups)==52
lift.attempt(base,[set(C) for C,q in groups for _ in range(q)],6)
