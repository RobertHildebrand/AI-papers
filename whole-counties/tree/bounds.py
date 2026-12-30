exec(open('guarded.py').read().split('def model')[0])
def masks():
 M=Master(H,list(H),W,K,L,U);M.entry=dict.fromkeys(M.entry,0)
 for E in combinations(sorted(set(H)-D),S-len(D)):
  B=D|set(E)
  if M.conditional(B,10000)[0]!='reject':yield B
