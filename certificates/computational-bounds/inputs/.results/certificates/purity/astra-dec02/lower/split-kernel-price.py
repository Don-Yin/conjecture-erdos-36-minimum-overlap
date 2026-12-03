"""Independent improved denominator: C(u+v)<=C(u)+C(v) for unequal but same-sign sources.
If both negative-price cells I_i,I_{i+j} have matching width h, then (u,u+jh) with u in I_i
uses target 2u+jh in exactly two adjacent cells. To remove e units from both target cells,
charge 2e units at each of the two source cells. This is a continuous inequality, not just a
constraint at mesh nodes, since d(2u+jh)=2du. Preallocate disjoint phase blocks even for
indices encountered on both sides. Try independently several orderings and never add two
incompatible allocations.
"""
from library import *
import argparse,time
rf=__import__('refine-rebate')
def shift_step(p,n,j,ns):
    # k=2 with a translated second source; precisely the bipartite schedule below.
    return general_step(p,n,2,j,ns)
def general_step(p,n,k,j,ns):
    # C(ku+jh) <= (k-1) C(u) + C(u+jh). Pay from both negative cells exactly once per phase.
    assert j>=1 and k>=2;g=0;ii=np.arange(min(ns,(len(p)-j)//k,len(n)-j));pp=p[j:j+(len(p)-j)//k*k].reshape(-1,k)
    for r in (0,1):
        i=ii[((ii//j)&1)==r];m=i+j;cap=np.minimum.reduce([n[i]//(k*(k-1)),n[m]//k,pp[i].min(axis=1)]);pp[i]-=cap[:,None];n[i]-=k*(k-1)*cap;n[m]-=k*cap;g+=k*sum(map(int,cap))
    return g
def price(cert,P=32768,K=32,ns=2000,maxJ=1440):
    bounds=rf.bounds_full(cert,2,P);best=0; orders=[];qstar=0
    for pos,neg in bounds:
        def one(kind):
            pp=pos.copy();nn=neg.copy();d=0
            def dil(kk):
                nonlocal d
                for k in kk:
                    L=min(ns,2*P//k);u=pp[:k*L].reshape(L,k);c=np.minimum(nn[:L]//(k*k),u.min(1));nn[:L]-=k*k*c;u-=c[:,None];d+=k*sum(map(int,c))
            def shi(jj):
                nonlocal d
                for j in jj:d+=shift_step(pp,nn,j,ns)
            scal=[1,2,3,4,5,6,8,10,12,16,20,24,32,40,48,58,70,84,100,125,150,180,220,265,320,380,450,500,550,620,720,820,1000,1200,1400,1600]; js=[j for j in scal if j<=maxJ]
            if kind==0:dil(range(2,K+1));shi(js)
            elif kind==1:dil([2,3]);shi(js);dil(range(4,K+1))
            elif kind==2:dil([2]);shi(js[::-1]);dil(range(3,K+1))
            elif kind==3:shi(js[::-1]);dil(range(2,K+1))
            elif kind==4:dil(range(2,8));shi(js[::-1]);dil(range(8,K+1))
            elif kind in (5,6):
                dil(range(2,K+1) if kind==5 else range(2,5)); off=[1,8,32,96,224,448,768,1152];
                for k in [3,4,5,6,8,12,16]:
                    for j in off:
                        if j<=maxJ:d+=general_step(pp,nn,k,j,ns)
                if kind==6:dil(range(5,K+1))
                shi(js[::-1]);
            assert nn.min()>=0 and pp.min()>=0;return d
        gs=[one(k) for k in range(7)];orders.append(gs.index(max(gs)));best+=max(gs)
    return F(best,P*rf.AB),orders

def run():
    p=argparse.ArgumentParser();p.add_argument('--joint',required=True);p.add_argument('--count',type=int,default=3);p.add_argument('--tag',default='mixed');p.add_argument('--P',type=int,default=32768);p.add_argument('--K',type=int,default=40);p.add_argument('--ns',type=int,default=1800);p.add_argument('--maxJ',type=int,default=1200);o=p.parse_args();ss=json.loads((ROOT/f'joint-{o.joint}.json').read_bytes()); d=cached('base');rr=list(walk(d));rows=sorted(ss['remaining_at_target'] or ss['worst_50'],key=lambda z:F(z[2]));tm=time.monotonic();fn=ROOT/f'refined-{o.tag}.jsonl';seen={json.loads(l)['path'] for l in fn.open()} if fn.exists() else set()
    with fn.open('a') as out:
        for ix,r in enumerate(rows[:o.count]):
            i,pa=r[:2];assert rr[i][0]==pa
            if pa in seen:continue
            D,od=price(rr[i][1]['leaf'],o.P,o.K,o.ns,o.maxJ);out.write(json.dumps({'path':pa,'id':i,'D':str(D),'P':o.P,'K':o.K,'ns':o.ns,'maxJ':o.maxJ,'orders':od,'variant':'pair-add'})+'\n');out.flush();
            if (ix+1)%4==0:print(f'[{ix+1}/{len(rows[:o.count])}] mixed source price, seconds {time.monotonic()-tm:.1f}',flush=True)
if __name__=='__main__':run()
