"""A stored leaf yields a concave quadratic minorant in the pinned moments; no new SDP.
Q_B(x)=base+(nu)*(x-xminNu) - mu*(x-L)*(x-U)/4. This follows by restoring the exact
secant slack (before secantization) and the exact moment price nu*x (before taking its min).
The inequality holds even outside the source box: the only place that needed x in the box was
in dropping precisely these two terms. For old diagonal leaves use ap for both mu blocks.
"""
from local import *
from functools import lru_cache
import numpy as np,time
ms=[1,11,12,13,14,15,17,18]; idx=np.array(ms)-1
@lru_cache(4096)
def fnum(x): return float(F(x))
def parsebox(k): return {int(m):tuple(map(F,row.split(','))) for m,row in [s.split(':') for s in k.split(';')]}
def bxarr(b):return np.array([b[m] for m in ms],float).reshape(2*len(ms),2)
def fetch(ref):
    where,at=ref
    if isinstance(where,str): return lookup(cached(where),at)[0]['leaf'],lookup(cached(where),at)[1]
    h=journal(where);h.seek(at); r=json.loads(h.readline());return r['leaf'],parsebox(r['key'])
@lru_cache(None)
def journal(i): return (M/f'runs/full-067-part{i}of2.memo.jsonl').open('rb')
@lru_cache(None)
def cached(k): return checked(C/'full-066.json',HASH) if k=='base' else checked(M/'trials/sub-067.json','0c49e040813cf875fa157edacd050817236d498c8b142b2f629753c7b1effa2e')
def terms(l):
    def get(k):return np.array(l[k],float)[idx]
    mu=np.column_stack([get('muE'),get('muO')]).ravel() if 'd' in l else np.column_stack([get('ap'),get('ap')]).ravel(); nu=np.column_stack([get('nuE'),get('nuO')]).ravel(); return mu,nu

def build():
    d=cached('base');t=cached('trial'); assert all(d[k]==t[k] for k in ('N','modes','omega','root','multiplier'))
    mats=[];refs=[];own=[];paths=[];nodes={};src={};start=time.monotonic()
    def put(ref,l,bb,bound):
        mu,nu=terms(l); a=bb[:,0]; b=bb[:,1]; offset=bound-np.sum(.25*mu*a*b+np.minimum(nu*a,nu*b))
        mats.append(np.r_[offset,nu+.25*mu*(a+b),-.25*mu]);refs.append(ref)
    for p,n,b in walk(d):
        bb=bxarr(b); own.append(bb); paths.append(p); nodes[p]=n['leaf'];put(['base',p],n['leaf'],bb,n['float_bound'])
    for p,n,b in walk(t,skip_window=True):
        if p in nodes and n['leaf']==nodes[p]:continue
        put(['trial',p],n['leaf'],bxarr(b),n['float_bound']);
    for i in (0,1):
        h=journal(i); h.seek(0)
        while True:
            pos=h.tell();l=h.readline()
            if not l:break
            r=json.loads(l)
            if 'leaf' not in r:continue
            bs=[s.split(':') for s in r['key'].split(';')]; assert [int(m) for m,_ in bs]==ms
            bb=np.array([[fnum(v) for v in x.split(',')] for m,x in bs]).reshape(16,2);put([i,pos],r['leaf'],bb,.38067019)
        print(f'[{i+1}/2] journals processed, total {len(refs)} cuts {time.monotonic()-start:.1f}s',flush=True)
    np.savez(ROOT/'library.npz',cuts=np.array(mats),own=np.array(own));save('refs.json',refs);save('paths.json',paths)
if __name__=='__main__':build()
