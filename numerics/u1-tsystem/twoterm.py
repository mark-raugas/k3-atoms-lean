import sys, cmath, math
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'cap'))
from flint import acb, arb, ctx
import dcert
from mpmath import beta as B, mpf
ctx.prec = 200
be = float(B(0.75,1.5)); B142=float(B(0.25,0.5))
e = lambda x: cmath.exp(1j*math.pi*x)
K = [-be*e(0.25), e(-0.25)*B142/16, (1617/2048)*be*e(0.25), -7.03472675*(1-1j), -228.026647*(1+1j)]
mu = [1.25-2.5*k for k in range(5)]
def Zm(a,N): return sum(K[k]*a**mu[k] for k in range(N))
def Zp(a,N): return sum(-1j*(-1)**k*K[k]*a**mu[k] for k in range(N))
# reality checks
for k in range(5):
    print(k, 'conj K + i(-1)^k K =', abs(K[k].conjugate()+1j*(-1)**k*K[k]), ' A_2k=', (-1)**k*e(3*mu[k]/5)*K[k])
c2 = 2*e(0.1)
def D(a):
    v,_ = dcert.D_ball(acb(a.real,a.imag)); return complex(v.real.mid(), v.imag.mid())
N=5
for r in [20, 40]:
  for th in [0.1,0.3,0.5,0.6,0.7,0.8,0.9,0.95]:
    a = r*e(th)
    d = D(a)/c2
    # two-term residual: log d - Zm - log(1+e^{Zp})
    two = cmath.log(d*cmath.exp(-Zm(a,N))/(1+cmath.exp(Zp(a,N))))
    three = cmath.log(d/(cmath.exp(Zm(a,N))+cmath.exp(Zm(a,N)+Zp(a,N))+cmath.exp(Zp(a,N))))
    print(f"r={r} th={th}pi  ReZp={Zp(a,N).real:8.2f} ReZm={Zm(a,N).real:8.2f}  two-term resid {abs(two):.2e}  three-term resid {abs(three):.2e}", flush=True)
