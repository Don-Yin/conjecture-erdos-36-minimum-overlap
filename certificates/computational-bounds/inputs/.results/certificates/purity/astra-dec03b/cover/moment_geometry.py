"""Rigorous support functions for |phi|<=1 and integral phi=0, original 16 moment coordinates.
An integer plane [t,c1,...,c16] bounds c.m <= int |t+sum c_j b_j(x)| dx. Both signs cost the same.
Enclose the integral by composite endpoint trapezoids for |linear interpolant| plus M2/N^2 on [-1,1].
N grid intervals = 2048; max interpolation remainder = M2 (2/N)^2/8. No quadrature estimate trusted.
"""
from cover_base import *
import math
from functools import lru_cache
N=2048;SC=1<<26
@lru_cache(None)
def grid():
 from flint import arb,fmpq,ctx
 old=ctx.prec;ctx.prec=96;ctx.threads=1;G={}
 try:
  for m in MS:
   co=[];sn=[]
   for j in range(N+1):
    a,b=arb(fmpq(2*m*(2*j-N),N)).sin_cos();ii=round(float(b)*SC);kk=round(float(a)*SC);assert abs(b*SC-ii)<1 and abs(a*SC-kk)<1;co.append(ii);sn.append(kk)
   G[m]=(co,sn)
 finally:ctx.prec=old
 return tuple(G[m][i] for m in MS for i in (0,1))
@lru_cache(maxsize=5000)
def support(coeff):
 assert len(coeff)==17 and all(type(v)==int for v in coeff);t=coeff[0];c=coeff[1:];G=grid();ys=[t*SC]*(N+1);d2=0;err=0
 for j,v in enumerate(c):
  if v:
   ys=[x+v*b for x,b in zip(ys,G[j])];err+=abs(v);d2+=(2*MS[j//2])**2*abs(v)
 # Error from each sampled value is at most err/SC; total interval length is 2.
 y=2*sum(map(abs,ys))-abs(ys[0])-abs(ys[-1]);return F(y,N*SC)+F(2*err,SC)+F(d2,N*N)
@lru_cache(None)
def axis():
 ls=[]
 for j in range(16):
  cs=[0]*17
  if j==0:cs[0]=-1;cs[j+1]=2
  else:cs[j+1]=1
  ls.append(support(tuple(cs))/cs[j+1])
 return tuple(ls)
def clip(b):return tuple((max(l,-u),min(h,u)) for (l,h),u in zip(b,axis()))
def void(b):return next((j for j,(l,h) in enumerate(b) if l>h),None)
def plane_id(c):return ','.join(str(x) for x in c)
def parse_plane(k):
 row=tuple(map(int,k.split(',')));assert plane_id(row)==k and len(row)==17 and math.gcd(*row)==1 and any(row[1:]);return row

def afloor(a,rows,b,du):
 # Expanded coefficient proposal evaluator; replay.py uses unexpanded endpoint terms instead.
 q=list(a.comb(tuple(tuple(r) for r in rows),True))
 for k,num,den in du:
  assert type(num)==type(den)==int and num>0 and den>0;v=parse_plane(k);w=F(num,den);q[0]-=w*support(v);q[1:17]=[x+w*c for x,c in zip(q[1:17],v[1:])]
 return q[0]+sum(min(l*(q[j+1]+l*q[j+17]),h*(q[j+1]+h*q[j+17])) for j,(l,h) in enumerate(b))
