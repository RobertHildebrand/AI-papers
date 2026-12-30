"""Rebalance the retained Illinois region from the construction search."""
worker="illinois"
exec(open('guarded.py').read().split('if __name__')[0])
from localdata import loadlocal
Path("results").mkdir(exist_ok=True)
Path("retry").mkdir(exist_ok=True)
case='IL_CD';setup(rows[4]);start=clock();stop=start+300;proof=[];rng=random.Random(872)
G,I,p=loadlocal('il');ix={a:i for i,a in enumerate(F)};C=[ix[a[:5]] for a in I]
lift=Lift(G,I,p,C)
V={98, 36, 5, 46, 15, 48, 49, 52, 21, 55}
parts=[{64, 101, 71, 8, 73, 77, 47, 19, 83, 53, 93, 87, 89, 28, 61}, {37, 9, 11, 45, 14, 20, 22, 56, 26, 91, 31}, {1, 10, 12, 16, 17, 23, 24, 25, 27, 29, 32, 34, 38, 39, 40, 43, 50, 57, 60, 63, 67, 69, 72, 75, 76, 79, 82, 86, 90, 92, 94, 95, 96, 99}, {0, 33, 65, 35, 4, 97, 6, 7, 100, 42, 74, 80, 84, 85, 54, 88, 62}, {2, 66, 68, 41, 13, 78, 81, 58, 59, 30}, {18, 3, 51, 70, 44}]
assert set().union(V,*parts)==set(H)
for j in range(15):
 lift.attempt(D,[V]*11+parts,5)
 if cap<=10:break
