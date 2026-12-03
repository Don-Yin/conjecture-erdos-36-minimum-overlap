"""For structurally weak kernels only, strengthen the certified same-direction dilation rebate
via a denser shift grid, more step ratios and several greedy packing orders. Every allocation
is a lower bound; take the maximum over alternative packings, never add overlapping packings.
"""
from library import *
import argparse,math,time
from flint import arb,ctx
from functools import lru_cache
from fractions import Fraction as F
S=1<<22;A=1<<27;AB=A*S;Z=1<<83;KMAX=96
@lru_cache(255)
def basegrid(N,om,P,extent):
    assert N*extent<Z//100 and P>=16384 and P&(P-1)==0; scale=Z//S;arg=F(om,P);fs=lambda k: (-1)**(k//2)*arg**k/math.factorial(k)
    co=sum(fs(2*j) for j in range(7));sn=sum(fs(2*j+1) for j in range(7));assert abs(arg**14/math.factorial(14))+abs(arg**15/math.factorial(15))<F(1,8*Z);cc,ss=round(co*Z),round(sn*Z); X=Z;Y=0;off=Z//2;n=N*extent;assert 6*n*S*1000<Z; tt=np.empty((2,n+1),np.int64);kadd=scale//2
    # Complex multiply at fixed scale Z. Induct error <=6*j/Z since each step <=2/Z+1/Z and j<<Z.
    for j in range(n+1):
        tt[0,j]=(X+kadd)//scale;tt[1,j]=(Y+kadd)//scale;X,Y=(X*cc-Y*ss+off)//Z,(X*ss+Y*cc+off)//Z
    ids=np.outer(np.arange(1,N+1),np.arange(extent+1));return np.vstack([np.full(extent+1,S),tt[0,ids],tt[1,ids]])

def bounds_full(cert,om,P=32768):
    aa=list(map(F,cert['alpha'])) if 'd'in cert else [F(x)-F(y) for x,y in zip(cert['ap'],cert['a'])];bb=list(map(F,cert['beta']));N=len(aa);coeff=[F(cert['kappa']),*aa,*bb];c=np.array([round(v*A) for v in coeff],np.int64);g=basegrid(N,om,P,2*P); e=F(501,1000)*sum(map(abs,map(int,c[1:])))+AB*sum(abs(v-F(int(r),A)) for v,r in zip(coeff,c));h2=sum((om*j)**2*(abs(a)+abs(b)) for j,(a,b) in enumerate(zip(aa,bb),1));err=math.ceil(e+AB*h2/(8*P*P));assert S*sum(abs(int(x)) for x in c)+err<2**60
    m=[]
    for s in (1,-1):
        co=c.copy();co[N+1:]*=s;y=co@g;m.append((np.maximum(0,np.minimum(y[:-1],y[1:])-err),np.maximum(0,-np.maximum(y[:-1],y[1:])-err)))
    return m

def greedy(pos,neg,order,ns,P):
    # Same k dilation from J_i to kJ_i; pay k^2*n at source and n at each of k target cells.
    p=pos.copy();n=neg.copy();g=0
    for k in order:
        st=min(ns,len(p)//k);gk=p[:k*st].reshape(st,k);debit=np.minimum(n[:st]//(k*k),gk.min(axis=1));n[:st]-=debit*k*k;gk-=debit[:,None];g+=k*sum(map(int,debit))
    assert p.min()>=0 and n.min()>=0;return g
def price_brute(cert,P,K,ns):
    n=K;order=[list(range(2,n+1)), list(range(3,n+1))+[2],list(range(4,n+1))+[3,2],list(range(5,n+1))+[4,3,2]]; m=bounds_full(cert,2,P);best=0;details=[]
    for pos,neg in m:
        gs=[greedy(pos,neg,z,ns,P) for z in order];details.append(gs.index(max(gs)));best+=max(gs)
    return F(best,P*AB),details

def run():
    p=argparse.ArgumentParser();p.add_argument('--joint',required=True);p.add_argument('--count',type=int,default=20);p.add_argument('--P',type=int,default=32768);p.add_argument('--K',type=int,default=64);p.add_argument('--ns',type=int,default=32768);p.add_argument('--label',default='x');p.add_argument('--include-remaining',action='store_true');o=p.parse_args();ss=json.loads((ROOT/f'joint-{o.joint}.json').read_bytes());d=cached('base');rr=list(walk(d));seq=ss['remaining_at_target'] if o.include_remaining else ss['worst_50'];seq=sorted(seq,key=lambda z:F(z[2]));tm=time.monotonic();f=ROOT/f'refined-{o.label}.jsonl';old=[]
    if f.exists():old=[json.loads(z)['path'] for z in f.open()]
    with f.open('a') as log:
        for z in seq[:o.count]:
            i,pa=z[:2];assert rr[i][0]==pa
            if pa in old:continue
            D,ds=price_brute(rr[i][1]['leaf'],o.P,o.K,o.ns);re={'path':pa,'id':i,'D':str(D),'P':o.P,'K':o.K,'ns':o.ns,'orders':ds};log.write(json.dumps(re,separators=(',',':'))+'\n');log.flush();
            if (len(old)+1)%10==0:print(f'[{len(old)+1}/{min(o.count,len(seq))}] tighter rebate {time.monotonic()-tm:.1f}s',flush=True)
            old.append(pa)
if __name__=='__main__':run()
