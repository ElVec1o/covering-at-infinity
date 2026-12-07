# exact checks of constants quoted in paper.tex (small, bounded)
from fractions import Fraction as F
from math import floor, ceil
d=F(1,7); z=[F(a,11) for a in (28,40,47,54,67)]; v=[F(1)]+z
nn=lambda x:abs(x-floor(x+F(1,2)))
good=lambda l:all(nn(l*s)>=d for s in v)
pts={F(1,7),F(6,7)}
for s in v:
    for k in range(0,8):
        for e in (d,1-d):
            t=(k+e)/s
            if d<=t<=1-d: pts.add(t)
pts=sorted(pts); allp=pts+[(a+b)/2 for a,b in zip(pts,pts[1:])]
print("witness: any good in [1/7,6/7]:",any(good(t) for t in allp)," 1507/1000 good:",good(F(1507,1000)))
# Lemma A covering
S=[(0,0),(-2,-3),(-1,-3),(-1,-2),(-1,-1),(0,-1)]
bp=[F(*x) for x in [(1,5),(2,9),(1,4),(1,3),(3,8),(2,5),(4,9),(1,2),(3,5),(2,3),(1,1)]]
def gap(u):
    I=[]
    for a,b in S:
        c=(0,a,b); lo=max((u-c[j-1])/j for j in (1,2,3)); hi=min((6*u-c[j-1])/j for j in (1,2,3))
        if lo<=hi: I.append((lo,hi))
    cur=u
    for lo,hi in sorted(I):
        if lo<=cur: cur=max(cur,hi)
    return cur<u+1
fine=[F(1,5)+F(i,5*1000)*4 for i in range(1001)]
print("Lemma A gaps at breakpoints/mids:",any(gap(u) for u in bp+[(a+b)/2 for a,b in zip(bp,bp[1:])])," on grid:",any(gap(u) for u in fine))
# (a,b) classes of the pair lists
for k in [(0,0,0),(1,0,0),(1,1,0),(1,1,1),(1,1,2),(1,2,2)]: print(k,(k[1]-2*k[0],k[2]-3*k[0]),end='; ')
print()
# Lemma G1 longest interval
A=[(F(1,7),F(2,7)),(F(8,21),F(3,7)),(F(4,7),F(13,21)),(F(5,7),F(6,7))]
def best(c):
    return max([min(b+k,2*c)-max(a+k,c) for a,b in A for k in range(0,int(2*c)+2)]+[0])
g=[F(1,7)+F(i,12600) for i in range(0,12601)]
print("G1 min on [1/7,8/7]:",min(best(c) for c in g)," min on [3/7,3]:",min(best(F(3,7)+F(i,2520)) for i in range(6481)))
S0=7*2**30; L=2**30+147640574
print("ell>13/80:",F(L,S0)>F(13,80),float(F(L,S0)), "1+3/(1-4l)=",float(1+3/(1-4*F(L,S0))))
