"""Independent integer replay of one rational piecewise constant profile.
Computes all reflection correlations of the derivative jumps using exact finite-field NTT, CRT; integrates the integer slopes. No import of scorer, search, old table, or score arrays. Usage: python jump-replay.py TABLE OUTPUT [--collapse-late].
"""
import hashlib,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt
import numpy as np

def isprime(p):return p>1 and all(p%i for i in range(2,isqrt(p)+1))

def bit_reversal(N):
 x=np.zeros(N,dtype=np.int64)
 for i in range(1,N):x[i]=(x[i>>1]>>1)|((i&1)*(N>>1))
 return x

def ntt(arr,p,root,rev,inverse):
 N=len(rev);length=2;a=arr[:,rev].copy(order='C')
 if inverse:root=pow(root,-1,p)
 while length<=N:
  r=pow(root,N//length,p);powr=[1]
  for _ in range(length//2-1):powr.append(powr[-1]*r%p)
  z=a.reshape(-1,length);left=z[:,:length//2].copy();right=(z[:,length//2:]*np.array(powr,dtype=np.int64))%p;z[:,:length//2]=(left+right)%p;z[:,length//2:]=(left-right)%p;length*=2
 if inverse:a=(a*pow(N,-1,p))%p
 return a

def independent(H,D,K,cuts):
 n=len(H[0]);m=len(H);assert n>0 and D>0 and K>0 and len(cuts)==m and cuts[0]==0 and all(0<=a<b<=K for a,b in zip(cuts,cuts[1:]+[K]));assert all(len(h)==n and min(h)>=0 and max(h)<=D for h in H)
 mass=sum(sum(h)*(r-l) for h,l,r in zip(H,cuts,cuts[1:]+[K]));assert 2*mass==n*K*D
 def jumps(H):return [[x-y for x,y in zip(H[0]+[0],[0]+H[-1])]]+[[x-y for x,y in zip(h1,h0)]+[0] for h0,h1 in zip(H,H[1:])]
 af=jumps(H);bg=jumps([[D-v for v in h] for h in H]);delta=sorted({(x-y+K//2)%K-K//2 for x in cuts for y in cuts}); spec=[]
 for i,x in enumerate(cuts):
  for j,y in enumerate(cuts):
   d=(x-y+K//2)%K-K//2; e=(x-y-d)//K; spec.append((i,j,delta.index(d),e))
 N=1<<(2*n+3).bit_length(); rev=bit_reversal(N);M=1;bound=(n+1)*m*m*D*D; used=[];crt=None
 # A full integer derivative change at a signed tick has absolute value <=bound. Check all selected moduli and the multiplicative orders, not a fixed table of assumed primes.
 for l in range((2**31-2)//N,0,-1):
  p=l*N+1
  if not isprime(p):continue
  assert (p-1)**2<2**63
  t=2;root=pow(t,l,p)
  while pow(root,N//2,p)!=p-1:t+=1;root=pow(t,l,p)
  assert pow(root,N,p)==1 and gcd(M,p)==1; used.append(p)
  z=np.zeros((2*m,N),np.int64);z[:,:n+1]=np.array([[t%p for t in row] for row in af]+[[t%p for t in reversed(row)] for row in bg],dtype=np.int64);z=ntt(z,p,root,rev,False)
  products=np.array([-(z[i]*z[m+j]%p)%p for i,j,_,_ in spec]);values=ntt(products,p,root,rev,True)[:,:2*n+1];rows=np.zeros((len(delta),2*n+1),dtype=np.int64)
  for v,(i,j,d,e) in zip(values,spec):
   if e==0:rows[d]=(rows[d]+v)%p
   elif e==1:assert v[-1]==0;rows[d,1:]=(rows[d,1:]+v[:-1])%p
   else:assert e==-1 and v[0]==0;rows[d,:-1]=(rows[d,:-1]+v[1:])%p
  if crt is None:crt=rows.astype(object)
  else:crt+=M*(((rows-np.array(crt%p,dtype=np.int64))*pow(M,-1,p))%p).astype(object)
  M*=p
  if M>2*bound:break
 assert M>2*bound; crt=np.where(crt>M//2,crt-M,crt); assert max(abs(t) for t in crt.flat)<=bound
 val=slope=0;prev=-n*K+delta[0];peak=-1;at=[];dig=hashlib.sha256()
 for j in range(2*n+1):
  for i,d in enumerate(delta):
   t=(j-n)*K+d;val+=(t-prev)*slope; assert val>=0;prev=t; dig.update(f'{t} {val}\n'.encode());slope+=int(crt[i,j]);
   if val>peak:peak=val;at=[t]
   elif val==peak:at.append(t)
 assert val==slope==0
 # Enumerate actual signed knot differences by bitsets per offset pair independently of the score arithmetic.
 coords=[]
 for idx in range(m):
  if idx==0:coords.append([0]+[i for i in range(1,n) if H[0][i]!=H[-1][i-1]]+[n])
  else:coords.append([i for i in range(n) if H[idx][i]!=H[idx-1][i]])
 masks=[0]*len(delta)
 for a,b,d,e in spec:
  rev=sum(1<<(n-j+1) for j in coords[b]);mask=0
  for i in coords[a]:mask|=rev<<i
  mask=(mask<<e) if e>=0 else (mask>>-e); masks[d]|=mask
 assert all(mask&1==0 and mask.bit_length()<=2*n+2 for mask in masks);assert all(any((s-d)%K==0 and masks[j]>>((s-d)//K+n+1)&1 for j,d in enumerate(delta)) for s in at)
 # Direct sweep all maxima, valid without the transform, including truncated support.
 knot=[k*K+d for k in range(n) for d in cuts]+[n*K];he=[h[k] for k in range(n) for h in H]
 for s in at:
  i=j=z=0
  while i<len(he) and j<len(he):
   a=max(knot[i],s+knot[j]);b=min(knot[i+1],s+knot[j+1]);
   if b>a:z+=(b-a)*he[i]*(D-he[j]);
   c=knot[i+1];e=knot[j+1]+s;i+=c<=e;j+=e<=c
  assert z==peak
 score=F(2*peak,n*K*D*D);return {'exact_upper':str(score),'upper_ceil18':str((score.numerator*10**18+score.denominator-1)//score.denominator),'integer_peak':str(peak),'argmax_ticks':list(map(str,at)),'physical_argmax':[str(F(2*s,n*K)) for s in at],'physical_mass':str(F(2*mass,n*K*D)),'mass_tick_height':str(mass),'height_box_ticks':[str(min(map(min,H))),str(max(map(max,H))),str(D)],'all_event_digest':dig.hexdigest(),'all_signed_event_superset_count':(2*n+1)*len(delta),'actual_signed_knot_differences':sum(mask.bit_count() for mask in masks),'actual_knot_coordinates':sum(map(len,coords)),'actual_knots_per_offset':list(map(len,coords)),'every_actual_knot_difference_scored':True,'every_peak_directly_swept':True,'terminal_slope_and_value_zero':True,'crt_prime_moduli_checked':used,'modulus_product_exceeds_twice_coefficient_bound':True}

def replay(path,out,collapse):
 raw=Path(path).read_bytes();z=json.loads(raw);H=[list(map(int,h)) for h in z['heights']];D=int(z['height_denominator']);K=int(z['width_den']);cuts=list(map(int,z['offsets']));n=z['base_cells'];assert len(H[0])==n
 if collapse:
  assert len(H)==3;A,B=cuts[1:]; M=D*(K-A); h0=[h*(K-A) for h in H[0]];h1=[a*(B-A)+b*(K-B) for a,b in zip(*H[1:])];c=gcd(M,*h0,*h1);M//=c;H2=[[h//c for h in h0],[h//c for h in h1]];assert all(D*(A*x+(K-A)*y)==M*(A*e+(B-A)*m+(K-B)*l) for x,y,e,m,l in zip(*H2,*H));D=M;H=H2;cuts=cuts[:2]
 r=independent(H,D,K,cuts);r.update(table=Path(path).name,table_sha256=hashlib.sha256(raw).hexdigest(),collapsed_last_two_at_fixed_cell_means=collapse,width_ticks=str(K),height_denominator=str(D),offsets=list(map(str,cuts))); assert collapse or z['exact_upper']==r['exact_upper'];Path(out).write_text(json.dumps(r,indent=1)+'\n');print(r['exact_upper'],r['actual_signed_knot_differences'],r['all_event_digest'],flush=True)
if __name__=='__main__':replay(sys.argv[1],sys.argv[2],'--collapse-late' in sys.argv[3:])
