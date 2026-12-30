import sys
seed=int(sys.argv[1]);sys.argv=[sys.argv[0],'28']
exec(open('alternate.py').read().replace('idx+9731','idx+'+str(seed)).replace("'alternate/","'"+str(seed)+"/").replace('packet(int(i),85)','packet(int(i),55)'))
