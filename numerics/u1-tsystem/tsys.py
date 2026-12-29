import sys, time
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'cap'))
from flint import acb, arb, ctx
import dcert
ctx.prec = 160
w = dcert.omega()
c1 = 4*acb(0, arb.pi()/5).exp()
c2 = 2*acb(0, arb.pi()/10).exp()
pts = [acb(0), acb(3,1), acb(-6.25), acb(0,10), acb(-20,5), acb(12,7)]
for a in pts:
    t=time.time()
    Da,_ = dcert.D_ball(a); Db,_ = dcert.D_ball(a/w**2); Dc,_ = dcert.D_ball(a/w)
    lhs = Da*Db; rhs = c1 + c2*Dc
    print(a.str(5,radius=False), 'lhs', lhs.str(15,radius=False), 'rhs', rhs.str(15,radius=False),
          'diff', (lhs-rhs).str(3), 'overlap', lhs.overlaps(rhs), f'{time.time()-t:.1f}s', flush=True)
