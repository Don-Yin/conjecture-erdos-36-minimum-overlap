"""Independently prices same-sign C(k u)<=k C(u) dilations on ANY rational Fourier kernel.
Exact sample table via Arb enclosure then integer dot products. General frequencies n*omega
for omega positive integer. Greedy refinements cannot double-spend sign budgets. The same
kernel may support many unrelated old moment boxes through the separate quadratic transfers.
"""
from local import *
import numpy as np, math,time
from flint import arb,ctx
from functools import lru_cache
SCALE_A=1<<27;SCALE_B=1<<22;AB=SCALE_A*SCALE_B
@lru_cache(None)
def trigtable(N,om,P,extent):
    ctx.prec=80;ctx.threads=1; nmax=N*extent;cache=np.empty((2,nmax+1),np.int64);S=SCALE_B
    # Exact dyadic inputs, Arb outward. Batch recurrence with exact dyadic rounding would also work.
    for j in range(nmax+1):
        sn,cs=arb(om*j/P).sin_cos(); a,b=round(float(sn)*S),round(float(cs)*S);assert abs(sn*S-a)<arb(501)/1000 and abs(cs*S-b)<arb(501)/1000;cache[:,j]=[a,b]
    ids=np.outer(np.arange(1,N+1),np.arange(extent+1));G=np.vstack([np.full(extent+1,S),cache[1,ids],cache[0,ids]]);assert abs(G).max()<=S;return G

def prices(cert,omega,P=16384,ns=640,K=32):
    om=int(F(omega));assert om==F(omega) and om>=1 and K*ns<=2*P and P&(P-1)==0;al=list(map(F,cert['alpha'])) if 'd' in cert else [F(a)-F(b) for a,b in zip(cert['ap'],cert['a'])];be=list(map(F,cert['beta']));N=len(al);cc=[F(cert['kappa']),*al,*be];assert len(be)==N;A=SCALE_A;B=SCALE_B;c=np.array([round(A*x) for x in cc],np.int64);G=trigtable(N,om,P,K*ns)
    beta_cut=N+1; e=sum(abs(x-F(int(v),A)) for x,v in zip(cc,c))*AB+F(501,1000)*sum(abs(int(t)) for t in c[1:]);d2=sum((om*i)**2*(abs(al[i-1])+abs(be[i-1])) for i in range(1,N+1));err=math.ceil(e+AB*d2/(8*P*P));upper=sum(abs(int(v)) for v in c)*B;assert upper+err<2**60
    D=0
    for s in (1,-1):
        cs=c.copy();cs[beta_cut:]*=s;y=cs@G;pos=np.maximum(0,np.minimum(y[1:],y[:-1])-err);neg=np.maximum(0,-np.maximum(y[1:ns+1],y[:ns])-err);
        for k in range(2,K+1):
            z=pos[:k*ns].reshape(ns,k);q=np.minimum(neg//(k*k),z.min(1));neg-=q*k*k;z-=q[:,None];D+=k*sum(map(int,q))
        assert neg.min()>=0 and pos.min()>=0
    return F(D,AB*P)
