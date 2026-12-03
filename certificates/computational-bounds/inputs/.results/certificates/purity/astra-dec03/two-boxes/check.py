"""No LP, SDP or search imports needed for arithmetic. Reconstruct the old tree and signed affine/quadratic terms independently. Optional --fresh-delta replays every added direct/standalone kernel (including its price) plus all old donors used by the new witnesses. The pre-existing structure price/margin data are reused."""
import sys,os,json,hashlib,argparse,time,math
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from copy import deepcopy
if not __debug__:raise SystemExit('refusing optimized python: assertions are required')
HERE=Path(__file__).resolve().parent
EXP=Path(os.environ.get('ERDOS36_EXPERIMENT_DIR',str(Path.cwd()/'experiments/exp_002_erdos36_overlap'))).resolve();DIR=EXP/'.results/certificates/purity/astra-dec02';L=DIR/'lower';S=DIR/'structure';M=EXP/'.intermediates/purity/stopped-067/mult';C=EXP/'.results/certificates/purity/multiplier-066'
sys.path.insert(0,str(M));sys.path.insert(0,str(L));SSEED='8676aa1607980b8ed093d4ccc17c99fc6f70f053f0508886b8e3db00fb6a8f0a';SSMALL='914576db6685dc76d4f72fa9e21ebb29a8131e12760e9c7ccd9693f4367f2f31';SJOINT='a8593bab9a49a9cf3c04793686fe2aefae597dc944b6b65cf6b5316545e128e6';NT=10**15;DEC=10**14;MODES=(1,11,12,13,14,15,17,18);IDS=(539,4015);H0=F(19033,50000);MARGIN=F('0.00000020037');REQ=F(380669,10**6)
digest=lambda a:hashlib.sha256(a).hexdigest();load=lambda p:json.loads(p.read_bytes())
def readchecked(p,h):
    a=p.read_bytes();assert digest(a)==h,('hash',p);return json.loads(a)
def tree(j):
    b0={int(m):tuple(map(F,v)) for m,v in j['root'].items()};assert set(b0)==set(MODES) and all(v==((0,2,0,2) if m==1 else (-2,2,-2,2)) for m,v in b0.items());stack=[('',j['tree'],b0)];ret=[]
    while stack:
        p,n,b=stack.pop();assert not n.get('window');
        if 'leaf' in n:ret.append((p,n['leaf'],b));continue
        m,t=n['split'];assert m in MODES and t in ('E','O');k=2*(t=='O');lo,hi=b[m][k:k+2];mid=(lo+hi)/2
        for bit,side in [(1,'hi'),(0,'lo')]:
            w=list(b[m]);w[k if bit else k+1]=mid;stack.append((p+str(bit),n[side],{**b,m:tuple(w)}))
    assert len(ret)==len(set(p for p,_,_ in ret))==7822;return ret

def check(o):
    start=time.monotonic();cert=load(HERE/o.certificate);small=readchecked(L/'small-final.json',SSMALL);joint=readchecked(L/'joint-phasel.json',SJOINT);seed=readchecked(C/'full-066.json',SSEED);fr=cert['frozen_joint'];assert cert['small_sha256']==SSMALL and cert['seed_sha256']==SSEED==small['source_sha256']==joint['source'] and fr['sha256']==SJOINT
    cv=readchecked(HERE/cert['independent_frozen_replay']['file'],cert['independent_frozen_replay']['sha256']);assert cv['small_sha256']==SSMALL
    if o.damage and ':' in o.damage:
        id,side=o.damage.split(':');del next(z for z in cert['parents'] if z['index']==int(id))['children'][side]
    elif o.damage=='negative-weight':cert['parents'][0]['children']['lo']['weighted_kernel_ids'][0][-1]=-1
    elif o.damage=='raise-target':cert['new_global_lower_exact']=str(F(cert['new_global_lower_exact'])+F(1,10**14))
    roots=tree(seed);ref={p:(i,n,b) for i,(p,n,b) in enumerate(roots)};cols=readchecked(S/'bound.json','f23810379df4c32a1a227540e144423e23d05a1ced3426132310daca43d36f95');assert small['structure_price_rows_sha256']==cols['price_rows_sha256']==joint['price_rows'];d={p:(F(u),F(v)) for p,u,v,_ in readchecked(S/'price-rows.json',cols['price_rows_sha256'])};mm={};assert set(d)==set(ref)
    for f,h in cols['margin_receipts_sha256'].items():
        doc=readchecked(S/f,h);assert doc['denominator']==NT and doc['source_sha256']==SSEED and F(doc['old_target'])==H0
        for p,a in doc['records']:assert p not in mm;mm[p]=F(a,NT)
    assert F(small['strict_old_uniform_margin'])==MARGIN and small['structure_margin_hashes']==cols['margin_receipts_sha256'];assert digest((M/'verify_mult.py').read_bytes())=='b5d3f5ce9b167cdb3619e6880950b8d11f2b3f60ed72efe0062d88441ed63410';assert digest((M/'verify_mult_iv.py').read_bytes())=='0ecc19738c86bde2edbc745b7abc2f866e64bd557292a3de7872cb754271ed63'
    import re
    assert len(small['old_mpmath_replay_sha256'])==2
    for part,h in enumerate(small['old_mpmath_replay_sha256']):
        blob=(C/f'full-066.iv-part{part}.log').read_bytes();assert digest(blob)==h and SSEED.encode() in blob;line=next(l for l in blob.decode().splitlines() if l.startswith(f'PART {part}/2 VERIFIED'));assert 'undecided boxes 0' in line and 'leaves replayed=3911' in line and 'target 19033/50000' in line and F(re.search(r'smallest margin ([^;]+);',line)[1])-F('2e-13')>MARGIN
    for row in small['extra_denominator_prices']:
        p=row['path'];u,v=d[p];d[p]=(u,max(v,F(row['D'])))
    def hbase(p):
        u,r=d[p];assert 0<=r<u;return (H0*u+max(MARGIN,mm.get(p,0)))/(u-r)
    sr=small['source_donors'];banks=[];fresh_ids=set();new_direct=[]
    for r in sr:
        head=seed if r['header']=='orig' else small['new_headers'][r['header']];mp=r['pinned_mode_indices'];assert len(mp)==8 and all(j*F(head['omega'])==2*m and 1<=j<=head['N'] for j,m in zip(mp,MODES));lf=r['leaf'];dmag=F(r['mass_ceiling'],r['denominator'])-F(r['rebate']);assert r['denominator']==NT and dmag>0;ds=[]
        for m,j in zip(MODES,mp):
            ends=list(map(F,r['source_box'][str(m)]));
            for a,t in enumerate('EO'):
                mu=F(lf['mu'+t if 'd'in lf else 'ap'][j-1]);nu=F(lf['nu'+t][j-1]);l,h=ends[a*2:a*2+2];assert mu>=0 and l<=h;ds.append((mu/(4*dmag),nu/dmag,min(nu*l,nu*h)/dmag,l,h))
        banks.append((F(r['numerator_floor'],NT)/dmag,ds))
    # Direct endpoint form, independent of common.py's weight-averaged polynomial coefficients.
    @lru_cache(maxsize=200000)
    def endpoint(i,k,sg,x):
        a,v,vmin,l,h=banks[i][1][k];y=sg*x;return v*y-vmin-a*(y-l)*(y-h)
    def rays(cuts,b):
        assert len(cuts)>0;den=0;num=0;sl=[[F(0),F(0)] for _ in range(16)]
        for i,se,so,w in cuts:
            assert type(i)==int and 0<=i<len(sr) and type(w)==int and w>0 and se in (-1,1) and so in (-1,1),'invalid signed ray/weight';num+=w*banks[i][0];den+=w
            for k in range(16):
                off=2*(k%2);l,h=b[MODES[k//2]][off:off+2];s=(se,so)[k%2];sl[k][0]+=w*endpoint(i,k,s,l);sl[k][1]+=w*endpoint(i,k,s,h)
        return (num+sum(min(a,b) for a,b in sl))/den
    def compact(p,b):
        r=small['overlay'].get(p)
        if r is None:return hbase(p)
        if r[0]=='direct':return direct(r[1:],p)
        assert r[0]=='cuts';return rays(r[1],b)
    def direct(nums,p):
        a,u=nums;r=d[p][1];assert type(a)==type(u)==int and u>NT*r;return F(a,NT)/(F(u,NT)-r)
    ps=cert['parents'];assert [r['index'] for r in ps]==list(IDS) and [z[0] for z in joint['remaining_at_target']]==list(IDS);assert F(joint['target'])==REQ and joint['excluded_at_target']==len(roots)-len(IDS) and len(joint['leaf_proofs'])==len(roots);assert F(cert['requested_target'])==REQ;F0=F(cert['new_global_lower_exact']);assert F0>=REQ>F(small['actual_lower']) and F(cert['strict_gain_over_prior'])==F0-F(small['actual_lower']);childvals=[]
    for a in ps:
        i=a['index'];p,n,b=roots[i];old=next(z for z in joint['remaining_at_target'] if z[0]==i);assert p==old[1]==a['path'] and F(a['parent_joint_lower'])==F(old[2])<REQ and compact(p,b)==F(a['parent_small_lower']) and F(a['parent_gap_to_target'])==REQ-F(old[2]);assert a['coordinate']==[15,'E'];l,h=b[15][:2];mid=(l+h)/2;assert list(map(F,a['endpoints']))==[l,h] and F(a['midpoint'])==mid and l<mid<h
        assert set(a['children'])=={'lo','hi'},f'missing necessary child: {i}; original parent does not reach target'
        for side,lo,hi in [('lo',l,mid),('hi',mid,h)]:
            x=a['children'][side];assert list(map(F,x['endpoints']))==[lo,hi];kid={**b,15:(lo,hi,*b[15][2:])};cs=x['weighted_kernel_ids'];z=rays(cs,kid);fresh_ids.update(c[0] for c in cs);assert z==F(x['exact_lower']) and int(DEC*z)==x['floor14'] and z>=F0;childvals.append(z)
    assert F(cert['smallest_child_exact'])==min(childvals);add=cv['witnesses'];seen=set();init_lows=[];frozen_lows=[];count=Counter();frozenrows=[];ex=cv['standalone_kernel_for_2224'];assert ex['id']==2224 and ex['path']==roots[2224][0] and ex['pinned_mode_indices']==list(MODES);assert {int(m):tuple(map(F,v)) for m,v in ex['source_box'].items()}==roots[2224][2] and ex['denominator']==NT
    for i,(p,n,b) in enumerate(roots):
        jj=joint['leaf_proofs'][i];assert p==jj[0] and type(jj[2])==int
        if i in IDS:continue
        frozenrows.append([i,*jj]);r=add.get(p)
        if r is None:z=compact(p,b);count['reuse_compact']+=1
        else:
            assert i==r['i'];seen.add(p);count[r['origin']]+=1
            if 'cuts'in r:z=rays(r['cuts'],b);fresh_ids.update(c[0] for c in r['cuts'])
            elif 'direct'in r:z=direct(r['direct'],p);new_direct.append((p,n,b,r['direct']))
            else:
                assert set(r)&{'standalone','direct','cuts'}=={'standalone'} and r['standalone'] is True and i==2224;reb=F(ex['rebate']);assert F(ex['mass_ceiling'],NT)>reb>=0;z=F(ex['numerator_floor'],NT)/(F(ex['mass_ceiling'],NT)-reb);assert z==F(ex['direct_lower'])
            assert z==F(r['lower']),('corroborating row',i)
        assert z>=F0,('uncovered frozen original box',i,p,z,F0);init_lows.append((z,i,p));frozen_lows.append((F(jj[2],DEC),i,p))
    fmin,fi,fp=min(frozen_lows);z,ii,pp=min(init_lows);assert seen==set(add) and cv['frozen_count']==fr['other_indices']==len(frozenrows)==7820 and cv['counts']==dict(count) and len(add)==cv['number_of_replaced_short_witnesses'] and count['reuse_compact']==cv['compact_receipts_used_unchanged'];assert int(z*DEC)==cv['frozen_floor14'] and F(cv['frozen_min_exact'])==z and ii==cv['frozen_min_index'] and pp==cv['frozen_min_path'];assert digest(json.dumps(frozenrows,separators=(',',':'),ensure_ascii=True).encode())==fr['rows_digest'] and [fi,fp,int(fmin*DEC)]==[fr['weakest_index'],fr['weakest_path'],fr['floor14_min']] and F(fr['lower_using_receipt_floor'])==fmin
    w=next(row for row in joint['worst_50'] if row[0]==fi);fexact=hbase(fp);assert fexact==F(w[2])==F(fr['limiter_exact_from_structure']) and w[1]==fp and w[-1]=='source-margin' and int(fexact*DEC)==fr['floor14_min'] and all(v>=fexact for v,i,p in frozen_lows if i!=fi);assert F0==min(z,fexact,*childvals) and int(F0*DEC)==cert['global_decimal_floor14'];assert [cert[k] for k in ['original_leaf_count','unchanged_original_leaves','split_original_leaves','replacement_subboxes','covered_new_partition_cells','new_kernels_in_two_refinements']]==[len(roots),len(frozenrows),len(IDS),len(childvals),len(childvals)+len(frozenrows),0]
    if o.fresh_delta:
        from local import init
        import verify_mult as ver
        from rebate import prices
        rf=__import__('refine-rebate');cs=__import__('check-small');envs={}
        def env(key):
            h=seed if key=='orig' else small['new_headers'][key];ver.PREC_GRAM=2048 if h['N']>=36 else 1024
            if key not in envs:envs[key]=init(h,0)
            return envs[key]
        usedpaths=set()
        for j,i in enumerate(sorted(fresh_ids)):
            r=sr[i];h=r['header'];en=env(h);mp=r['pinned_mode_indices'];box={k:tuple(map(F,r['source_box'][str(m)])) for k,m in zip(mp,MODES)};cs.calcn(r['leaf'],box,en,(r['numerator_floor'],r['mass_ceiling']),True)
            if r['rebate_kind']=='structural':
                a,b,p=r['source_reference'];assert a=='old' and b=='base' and ref[p][1]==r['leaf'] and d[p][1]>=F(r['rebate']);usedpaths.add(p)
            else:assert r['rebate_kind']=='computed' and prices(r['leaf'],en['omega'])>=F(r['rebate'])>=0
            if (j+1)%30==0 or j+1==len(fresh_ids):print(f'[{j+1}/{len(fresh_ids)}] needed old donor source integrals replayed, {time.monotonic()-start:.1f}s',flush=True)
        for p,n,b,nums in new_direct:cs.calcn(n,b,env('orig'),tuple(nums),True);usedpaths.add(p)
        for rr in small['extra_denominator_prices']:
            p=rr['path'];
            if p not in usedpaths and p!=fp:continue
            lf=ref[p][1]
            if rr.get('variant')=='pair-add':g,_=__import__('split-kernel-price').price(lf,rr['P'],rr['K'],rr['ns'],rr['maxJ'])
            else:g,_=rf.price_brute(lf,rr['P'],rr['K'],rr['ns'])
            assert g>=F(rr['D'])
        cs.calcn(ex['leaf'],roots[2224][2],env(ex['header']),(ex['numerator_floor'],ex['mass_ceiling']),True)
        if ex['rebate_kind']=='wide':eb,_=rf.price_brute(ex['leaf'],32768,64,32768)
        else:assert ex['rebate_kind']=='default';eb=prices(ex['leaf'],F(2))
        assert eb>=F(ex['rebate'])
    res={'verdict':'GLOBAL VERIFIED','fresh_delta':o.fresh_delta,'old_rows_held_fixed':len(frozenrows),'parent_count':len(IDS),'child_count':len(childvals),'partition_size':len(frozenrows)+len(childvals),'small_target_short_witnesses_supplemented':len(add),'small_old_donors_used_by_delta':len(fresh_ids),'direct_seed_witnesses_in_supplement':len(new_direct),'standalone_witnesses_replayed':1 if o.fresh_delta else 0,'minimum_child':str(min(childvals)),'minimum_original_index':ii,'minimum_original_path':pp,'exact_bound':str(F0),'floor14':int(DEC*F0),'strict_gain_over_0.380669':str(F0-REQ),'seconds':round(time.monotonic()-start,4)}
    if o.report:(HERE/o.report).write_text(json.dumps(res,indent=2)+'\n')
    print('GLOBAL VERIFIED',json.dumps(res,separators=(',',':')),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--certificate',default='split-certificate.json');ap.add_argument('--fresh-delta',action='store_true');ap.add_argument('--report');ap.add_argument('--damage',choices=['539:lo','539:hi','4015:lo','4015:hi','negative-weight','raise-target']);check(ap.parse_args())
