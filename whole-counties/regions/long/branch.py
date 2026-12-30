exec(open('hall.py').read().rsplit("if __name__",1)[0])
j=int(sys.argv[1])
w=[{4,29},{4,29,47},{4,47}][j]
assert {frozenset(C) for C,p in R if 4 in C}==set(map(frozenset,[{4,29},{4,29,47},{4,47}]))
R=thin([(C,p) for C,p in R if C==w or not C&(w-B)],B)
hall(R,B,19,21600,199+j)
