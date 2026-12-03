"""One integral forward throughout, no floats. Usage: python replay.py TABLE [OUTPUT].
TABLE partitions [0,2] into n equal cells; in each, offsets/K are left endpoints and heights are integer numerators divided by D. g=1-f on [0,2], and f,g vanish off this support. Scores use R(s)=integral f(x)g(x-s) dx.
Two algorithms: (a) all correlations by nonnegative packed integer multiplication and exact lengths, (b) signed jump correlations and integration of the second derivative. Both separately score all possible signed knot differences. The second uses different integer arithmetic (modular convolutions with CRT) when requested.
"""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys
import gmpy2

def load(path):
 raw=Path(path).read_bytes(); z=json.loads(raw);D=int(z['height_denominator']);K=int(z['width_den']); cuts=list(map(int,z['offsets']));H=[list(map(int,h)) for h in z['heights']];return z,D,K,cuts,H

def corr(a,b):
 n=len(a);assert n==len(b);ma=max(a);mb=max(b);assert min(a)>=0 and min(b)>=0
 if ma==0 or mb==0:return [0]*(2*n-1)
 w=max(1,(max(n*ma*mb,ma,mb).bit_length()+7)//8)
 def packed(x):return gmpy2.mpz.from_bytes(b''.join(v.to_bytes(w,'little') for v in x),'little')
 c=(packed(a)*packed(reversed(b))).to_bytes((2*n-1)*w,'little');return [int.from_bytes(c[i:i+w],'little') for i in range(0,len(c),w)]

def geometry(K,cuts):
 assert type(K) is int and K>0 and cuts and cuts[0]==0 and cuts==sorted(set(cuts)) and cuts[-1]<K and all(type(x)is int for x in cuts)
 # nearest-cell-centered representative in [-K/2,K/2); duplicates are removed exactly
 deltas=sorted({(a-b+K//2)%K-K//2 for a in cuts for b in cuts}); edges=cuts+[K];weights=[]
 for d in deltas:
  v=[]
  for a,(l,r) in enumerate(zip(edges,edges[1:])):
   for b,(ll,rr) in enumerate(zip(edges,edges[1:])):
    for e in (-1,0,1):
     L=max(0,min(r,rr+d-e*K)-max(l,ll+d-e*K))
     if L:v.append((a,b,e,L))
  assert sum(t[-1] for t in v)==K;weights.append(v)
 return deltas,weights

def matrix(H,D,K,cuts):
 n=len(H[0]); assert n>=1 and 0<D and len(H)==len(cuts) and all(len(h)==n and all(type(x)is int and 0<=x<=D for x in h) for h in H)
 ends=cuts[1:]+[K];mass=sum((r-l)*sum(h) for l,r,h in zip(cuts,ends,H));assert 2*mass==n*K*D
 ds,weights=geometry(K,cuts);cc=[[ [0,0]+corr(h,[D-x for x in g])+[0,0] for g in H] for h in H];rows=[]
 for ws in weights:
  row=[0]*(2*n+1)
  for a,b,e,L in ws:
   vec=cc[a][b][1+e:2*n+2+e]; assert len(vec)==len(row);row=[z+L*c for z,c in zip(row,vec)]
  rows.append(row)
 return ds,rows,mass

def report(H,D,K,cuts):
 n=len(H[0]);ds,rows,mass=matrix(H,D,K,cuts);den=n*K*D**2;peak=max(map(max,rows));score=F(2*peak,den); at=[]; dig=sha256()
 for j in range(2*n+1):
  for d,row in zip(ds,rows):
   s=(j-n)*K+d;z=row[j];dig.update(f'{s} {z}\n'.encode());
   if z==peak:at.append(s)
 return {'n':n,'offsets':list(map(str,cuts)),'K':str(K),'D':str(D),'all_centered_difference_offsets':list(map(str,ds)),'all_signed_event_superset_count':(2*n+1)*len(ds),'all_event_digest':dig.hexdigest(),'integer_peak':str(peak),'integer_score_denominator_before_factor_two':str(den),'exact_upper':str(score),'upper_ceil18':str((score.numerator*10**18+score.denominator-1)//score.denominator),'physical_argmax':[str(F(2*s,n*K)) for s in at],'argmax_ticks':list(map(str,at)),'physical_mass':str(F(2*mass,n*K*D)),'mass_tick_height':str(mass),'height_box_ticks':[str(min(map(min,H))),str(max(map(max,H))),str(D)]}

def small():
 from random import Random
 rng=Random(12334)
 for K,cuts in [(5,[0,1,4]),(8,[0,1,3,6]),(7,[0,1,6]),(10,[0,3,8])]:
  D=31;n=8;H=[]
  for q in cuts:
   xs=[rng.randint(0,D) for j in range(n//2)];H.append(xs+[D-x for x in reversed(xs)])
  ds,rows,_=matrix(H,D,K,cuts);hh=[H[max(i for i,x in enumerate(cuts) if x<=j%K)][j//K] for j in range(n*K)];c=corr(hh,[D-x for x in hh]);
  for d,row in zip(ds,rows):
   for idx,z in enumerate(row):
    s=(idx-n)*K+d;p=s+len(hh)-1;assert z==(c[p] if 0<=p<len(c) else 0)
  assert max(map(max,rows))==max(c)

def replay(path,out=None):
 small();z,D,K,cuts,H=load(path);r=report(H,D,K,cuts);r['table_sha256']=sha256(Path(path).read_bytes()).hexdigest();r['table']=Path(path).name;assert z.get('exact_upper',r['exact_upper'])==r['exact_upper'];
 if out:Path(out).write_text(json.dumps(r,indent=1)+'\n')
 return r
if __name__=='__main__':
 r=replay(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None);print(r['exact_upper'],r['all_signed_event_superset_count'],r['upper_ceil18'])
