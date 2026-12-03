"""Independent exact coverage verifier, with optional fresh Arb integrals and dilation packing.
Inputs: original seed/arb verifier and old interval logs (hashed), original structure component
price-rows.json and its eight numerator receipts (hashed), and ONE small overlay JSON.
No generated search arrays, stop journals, source ledgers, or interior box decisions enter replay.
"""
if not __debug__:
    raise SystemExit('Refusing optimized Python: use python -B, never -O, for certificate replay.')
from local import *
import argparse,time,importlib
import verify_mult as ver
from fractions import Fraction as F
from contextlib import contextmanager
from collections import Counter
from rebate import prices
from itertools import chain
ms=[1,11,12,13,14,15,17,18]; DG=10**15;T0=F('0.38066');RF=__import__('refine-rebate')

fresh_results={}
def calcn(cd,b,env,N,force):
    if not force:return
    LO,UP=N;key=(id(env),tuple(sorted(b.items())),hashlib.sha256(json.dumps(cd,separators=(',',':'),sort_keys=True).encode()).digest());
    if key in fresh_results:
        lb,hi=fresh_results[key];assert lb>=ver.q2arb(F(LO,DG)) and hi<=ver.q2arb(F(UP,DG));return
    seen=[];orig=ver.Trig.upper
    def wrap(self,*a,**k):
        val,n=orig(self,*a,**k)
        if k.get('positive_part'):seen.append(val)
        return val,n
    ver.Trig.upper=wrap
    try:ok,lb=ver.check_leaf(cd,b,env)
    finally:ver.Trig.upper=orig
    assert ok and len(seen)==1 and lb>=ver.q2arb(F(LO,DG)) and seen[0]<=ver.q2arb(F(UP,DG)),(ok,lb,LO,UP)
    fresh_results[key]=(lb,seen[0])

def multipolygon(head,root_box,donor_map,leaf,NN,DD,R):
    # Direct proof from N(q)>=n0 on the formal expression at source, with restored signed slacks.
    # Unbranched moments are left in [-2,2] just as in source (no new restriction).
    term=[F(NN,DG)];coef=[];sq=[]
    for k,m in zip(donor_map,ms):
        for t,mu_key,nu_key in [(0,'muE','nuE'),(2,'muO','nuO')]:
            w=F(leaf[mu_key if 'd' in leaf else 'ap'][k-1]);v=F(leaf[nu_key][k-1]); assert w>=0;l,u=root_box[m][t:t+2];term[0]-=w*l*u/4+min(v*l,v*u);coef.append(v+w*(l+u)/4);sq.append(-w/4)
    denom=F(DD,DG)-R;assert denom>0;return [x/denom for x in term+coef+sq]

def run():
    p=argparse.ArgumentParser();p.add_argument('json');p.add_argument('--fresh',action='store_true');p.add_argument('--damage',choices=['raise-target','negative-price','drop-one-necessary-box']);o=p.parse_args();doc=json.loads((ROOT/o.json).read_bytes());st=time.monotonic();T=F(doc['target']);d=checked(C/'full-066.json',doc['source_sha256']);S=ROOT.parent/'structure';assert doc['source_sha256']==HASH and hashlib.sha256((M/'verify_mult.py').read_bytes()).hexdigest()=='b5d3f5ce9b167cdb3619e6880950b8d11f2b3f60ed72efe0062d88441ed63410';
    if o.damage=='raise-target':T=F('0.39')
    elif o.damage=='negative-price':
        rec=next(r for r in doc['overlay'].values() if r[0]=='cuts');rec[1][0][-1]=-abs(rec[1][0][-1])-1
    elif o.damage=='drop-one-necessary-box':
        for pa in list(doc['overlay']):
            if doc['overlay'][pa][0]=='cuts':del doc['overlay'][pa];break
    baseline=checked(S/'bound.json','f23810379df4c32a1a227540e144423e23d05a1ced3426132310daca43d36f95')
    assert baseline['source_sha256']==HASH and doc['structure_margin_hashes']==baseline['margin_receipts_sha256'] and doc['structure_price_rows_sha256']==baseline['price_rows_sha256']
    mm={};
    for nm,sha in doc['structure_margin_hashes'].items():
        js=checked(S/nm,sha);assert js['old_target']==str(T0) and js['source_sha256']==HASH and js['price_sha256']==doc['structure_price_rows_sha256'] and js['denominator']==DG
        for pn,v in js['records']: assert pn not in mm;mm[pn]=F(v,DG)
    dd={p:(F(u),F(r)) for p,u,r,_ in checked(S/'price-rows.json',doc['structure_price_rows_sha256'])};roots=list(walk(d));assert set(dd)=={p for p,_,__ in roots} and len(roots)==len(dd)==7822; vals=F(doc['strict_old_uniform_margin']);assert vals==F('2.0037e-7')
    import re
    assert hashlib.sha256((M/'verify_mult_iv.py').read_bytes()).hexdigest()=='0ecc19738c86bde2edbc745b7abc2f866e64bd557292a3de7872cb754271ed63'
    for part,sha in enumerate(doc['old_mpmath_replay_sha256']):
        r=(C/f'full-066.iv-part{part}.log').read_bytes();assert hashlib.sha256(r).hexdigest()==sha and HASH.encode() in r; ln=next(l for l in r.decode().splitlines() if l.startswith(f'PART {part}/2 VERIFIED'))
        assert 'undecided boxes 0' in ln and 'leaves replayed=3911' in ln and 'target 19033/50000' in ln; rounded=F(re.search(r'smallest margin ([^;]+);',ln)[1]); assert rounded-F('2e-13')>vals
    assert len(doc['old_mpmath_replay_sha256'])==2
    for ix,row in enumerate(doc['extra_denominator_prices']):
        pa=row['path'];I,R=dd[pa];x=F(row['D']);old,b=lookup(d,pa);assert 'leaf'in old and x<I
        if o.fresh:
            if row.get('variant')=='pair-add':calc,ords=__import__('split-kernel-price').price(old['leaf'],row['P'],row['K'],row['ns'],row['maxJ'])
            else:calc,ords=RF.price_brute(old['leaf'],row['P'],row['K'],row['ns'])
            assert calc>=x
        dd[pa]=(I,max(x,R))
        if (ix+1)%50==0:print(f'[{ix+1}/{len(doc["extra_denominator_prices"])}] rigorous shift rebates {time.monotonic()-st:.1f}s',flush=True)
    qq=[];envs={}
    def environment(key):
        hdr=d if key=='orig' else doc['new_headers'][key];ver.PREC_GRAM=2048 if hdr['N']>=36 else 1024
        if key not in envs:envs[key]=init(hdr,0)
        return envs[key]
    for j,l in enumerate(doc['source_donors']):
        cd=l['leaf'];key=l['header'];headed=d if key=='orig' else doc['new_headers'][key];env=environment(key);om=F(headed['omega']); N=headed['N'];idx=l['pinned_mode_indices'];assert len(idx)==len(ms) and all(om*k==2*m for k,m in zip(idx,ms)) and all(1<=k<=N for k in idx);b0={int(m):tuple(map(F,row)) for m,row in l['source_box'].items()};assert set(b0)==set(ms) and all(len(row)==4 and row[0]<=row[1] and row[2]<=row[3] for row in b0.values());b1={k:b0[m] for k,m in zip(idx,ms)};NN,DD,sc=l['numerator_floor'],l['mass_ceiling'],l['denominator'];assert type(NN)==type(DD)==int and sc==DG;calcn(cd,b1,env,(NN,DD),o.fresh);r=F(l['rebate']);
        if l['rebate_kind']=='structural':
            ref=l['source_reference'];assert ref[:2]==['old','base'];orig,_=lookup(d,ref[2]);assert orig['leaf']==cd and key=='orig' and dd[ref[2]][1]>=r
        else:
            assert l['rebate_kind']=='computed' and r>=0
            if o.fresh: assert prices(cd,om)>=r
        qq.append(multipolygon(headed,b0,idx,cd,NN,DD,r));
        if (j+1)%40==0:print(f'[{j+1}/{len(doc["source_donors"])}] selected donor inequalities {time.monotonic()-st:.1f}s',flush=True)
    valsmin=None;nf=0;seen=set();rho=Counter()
    for j,(p,n,b) in enumerate(roots):
        u,r=dd[p];assert 0<=r<u;lb=(T0*u+max(vals,mm.get(p,0)))/(u-r);
        if p in doc['overlay']:
            seen.add(p);rec=doc['overlay'][p]
            if rec[0]=='direct':
                _,lo,hi=rec;assert type(lo)==type(hi)==int;calcn(n['leaf'],b,environment('orig'),(lo,hi),o.fresh);assert F(hi,DG)>r;lb=F(lo,DG)/(F(hi,DG)-r);nf+=1
            else:
                assert rec[0]=='cuts';q=[F(0)]*33;weights=rec[1];den=0
                for i,se,so,w in weights:
                    assert type(i)==int and 0<=i<len(qq) and type(w)==int and w>=0 and se in (-1,1) and so in (-1,1);den+=w
                    c=qq[i];q[0]+=w*c[0]
                    for k in range(16):q[1+k]+=w*c[1+k]*(se if k%2==0 else so);q[17+k]+=w*c[17+k]
                assert den>0;lb=q[0];k=0
                for m in ms:
                    for side in [0,2]:
                        a,c=q[1+k],q[17+k];l,h=b[m][side:side+2];assert c<=0;lb+=min(l*a+c*l*l,h*a+c*h*h);k+=1
                lb/=den
        assert lb>=T,(j,p,lb,T);valsmin=(lb,p) if valsmin is None else min(valsmin,(lb,p));
    assert set(doc['overlay'])==seen and valsmin[0]==F(doc['actual_lower']) and doc['decimal_floor_14']==int((valsmin[0]*10**14).__floor__()) and doc['leaves']==7822 and doc['is_global'] and doc['new_splits']==0
    print('GLOBAL VERIFIED',str(valsmin[0]),'floor14',doc['decimal_floor_14'],'leaves',len(roots),'fresh',o.fresh,'source_donors',len(qq),'fresh_direct',nf,'fresh_rebates',len(doc['extra_denominator_prices']),'seconds',time.monotonic()-st,flush=True)
if __name__=='__main__':run()
