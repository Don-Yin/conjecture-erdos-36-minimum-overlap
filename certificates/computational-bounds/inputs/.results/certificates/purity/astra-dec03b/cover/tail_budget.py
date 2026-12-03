"""Additional continuous denominator discount on |s|>=5/4, disjoint from the default short-lag
rebate (32*640/16384=5/4). For f,g=1-f on a length-2 interval, C(s)+C(-s)<=2-s: for each pair,
f(x)(1-f(y))+f(y)(1-f(x))<=1. With certified H>=H0>0, (C(s)/H,C(-s)/H) in [0,1]^2,
sum <= r=(2-s)/H0. If p,m=q(s)^+,q(-s)^+, M=max(p,m), m0=min(p,m), the savings relative to p+m
are 0 for r>=2, (2-r)*m0 for 1<=r<=2, and m0+(1-r)*M if 0<=r<=1. Monotone in p,m,s.
"""
from cover_base import *
import math
sys.path.insert(0,str(L));from local import M

def tail(lf,omega,P=16384):
 import verify_mult as vm
 from flint import arb,acb,acb_poly,ctx,fmpq
 assert type(P)==int and P%4==0 and P>=8;Q=2**45;old=ctx.prec;ctx.prec=112;ctx.threads=1;aa=list(map(F,lf['alpha'])) if 'd'in lf else [F(p)-F(n) for p,n in zip(lf['ap'],lf['a'])];bb=list(map(F,lf['beta']));assert len(aa)==len(bb);w=F(omega);M2=sum((i*w)**2*(abs(a)+abs(b)) for i,(a,b) in enumerate(zip(aa,bb),1));err=math.ceil(M2*Q/(8*P**2));z0=vm.q2arb(F(lf['kappa']));poly=acb_poly([acb(0)]+[acb(vm.q2arb(a),-vm.q2arb(b)) for a,b in zip(aa,bb)]);ht=19033*P;sm=0;nm=0
 def ends(j):
  theta=w*F(j,P);z=acb(0,fmpq(theta.numerator,theta.denominator)).exp();return tuple(int(((z0+poly(x).real)*Q).lower().floor().unique_fmpz()) for x in (z,z.conjugate()))
 try:
  prev=ends(5*P//4)
  for j in range(5*P//4,2*P):
   now=ends(j+1);x,y=[max(0,min(a,b)-err) for a,b in zip(prev,now)];lo=min(x,y);hi=max(x,y);r=(2*P-j)*50000
   if r<=ht:sm+=lo*ht+(ht-r)*hi
   elif r<=2*ht:sm+=(2*ht-r)*lo
   prev=now
 finally:ctx.prec=old
 return F(sm,P*Q*ht)
