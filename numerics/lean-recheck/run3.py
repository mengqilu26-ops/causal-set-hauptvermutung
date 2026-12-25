import sys
from fields import *
c=sys.argv[1]
if c=='B0': run('B',met3,[0.1,-0.2,0.4],0.4,0.0,5,N=50)
if c=='B1': run('B',met3,[0.1,-0.2,0.4],0.4,0.5,5,N=50)
if c=='C': run('C',met4,[0.1,-0.2,0.4,0.3],0.4,0.3,3,N=40)
