import mpmath as mp, time
from cubic import *
mp.mp.dps = 30
t=time.time()
d0 = D(0,0); print('D(0,0)', mp.nstr(d0,15), 'exact', mp.nstr(4*mp.cos(mp.pi/5)*mp.exp(1j*mp.pi/10),15), time.time()-t)
for (A,B) in [(0,1.5),(2+1j,-3+2j)]:
    print('W01', (A,B), mp.nstr(W01(A,B),15), 'exact', mp.nstr(2j*mp.exp(-1j*mp.pi/5),15))
# T-system at b != 0
a,b = mp.mpc(1.3,0.4), mp.mpc(-0.7,1.1)
lhs = D(a,b)*D(W5**-2*a, W5**-3*b); rhs = 4*mp.exp(1j*mp.pi/5) + 2*mp.exp(1j*mp.pi/10)*D(W5**-1*a, W5*b)
print('Tsys', mp.nstr(lhs,15), mp.nstr(rhs,15))
# precision check
mp.mp.dps=45
print('D(2+1j,-3+2j) dps45', mp.nstr(D(2+1j,-3+2j),20)); mp.mp.dps=30
print('D(2+1j,-3+2j) dps30', mp.nstr(D(2+1j,-3+2j),20), ' R=20:', mp.nstr(D(2+1j,-3+2j,R=20),20))
# periods on the slice
BETA = mp.beta(0.75,1.5); B14 = mp.beta(0.25,0.5)
Z = loop_periods(1,0, mp.mpc(0), mp.mpc(0,-1), mp.mpc(0,1), kmax=2, N=1600, ref=BETA*mp.exp(-3j*mp.pi/4))
print('Z0(g-)', mp.nstr(Z[0],15), mp.nstr(BETA*mp.exp(-3j*mp.pi/4),15))
print('Z2(g-)', mp.nstr(Z[1],15), mp.nstr(mp.exp(-1j*mp.pi/4)*B14/16,15))
print('Z4(g-)', mp.nstr(Z[2],15))
