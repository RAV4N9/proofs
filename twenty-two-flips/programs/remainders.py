
from fractions import Fraction as Fr
p=2**61-1
def mir(P,Q):
    dx,dy=Q[0]-P[0],Q[1]-P[1]; N=dx*dx+dy*dy
    c=1-Fr(2*dy*dy,N); s=Fr(2*dx*dy,N); k=2*(P[0]*dy-P[1]*dx)
    return c,s,Fr(k*dy,N),Fr(-k*dx,N)
def show(name,T,n):
    print('def %s : Fin %d → Whole'%(name,n))
    for i in range(n):
        c,s,x,y=mir(T[i],T[(i+1)%n])
        from math import lcm
        d=lcm(c.denominator,s.denominator,x.denominator,y.denominator)
        e=pow(d,-1,p); f=lambda v:int(v*d)*e%p
        print('  | %d => ⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d⟩'%(i,c*d,s*d,x*d,y*d,d,e,f(c),f(s),f(-c),f(x),f(y)))
show('w3',[(0,0),(14,0),(5,12)],3)
