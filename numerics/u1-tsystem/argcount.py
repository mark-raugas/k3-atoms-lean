import sys, cmath, math
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'cap'))
from flint import acb, ctx
import dcert
from mpmath import beta as B
ctx.prec = 200
be = float(B(0.75,1.5)); B142=float(B(0.25,0.5))
A = lambda r: be*r**1.25 + B142/16*r**-1.25
# R with A(R)/2pi = 7
lo,hi=1,100
for _ in range(80):
    mid=(lo+hi)/2
    if A(mid)/(2*math.pi) < 7: lo=mid
    else: hi=mid
R=lo; print('R',R)
def D(a):
    v,_ = dcert.D_ball(acb(a.real,a.imag)); return complex(v.real.mid(), v.imag.mid())
M=360
ths=[-0.2+ (1.0)*j/M for j in range(M+1)]   # in units of pi: -pi/5 .. 4pi/5
tot=0; prev=None; maxstep=0
for th in ths:
    v=D(R*cmath.exp(1j*math.pi*th))
    if prev is not None:
        d=cmath.phase(v/prev); tot+=d; maxstep=max(maxstep,abs(d))
    prev=v
print('Delta_H1 arg D / pi =', tot/math.pi, ' max step', maxstep, ' expected n_D/1 =', 2*round(A(R)/(2*math.pi)), '-> Delta/pi should be', round(A(R)/(2*math.pi))*2)
