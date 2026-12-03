"""Independently replay the integer flow and the global Dec03 overlay, with fresh Arb upper integrals.
Requires the hash-checked Dec02 baseline inputs, not scipy or the allocation solver output beyond integer rows.
Only this file, certificate.json and its three flow files are new proof inputs. No solver or search here.
"""
if not __debug__:raise SystemExit('assertions required')
from pathlib import Path
import os,sys,json,hashlib,time,argparse
from fractions import Fraction as F
from collections import defaultdict,Counter
from functools import lru_cache
W=Path(__file__).resolve().parent
E=Path(os.environ.get('ERDOS36_EXPERIMENT_DIR',str(Path.cwd()/'experiments/exp_002_erdos36_overlap'))).resolve();B=E/'.results/certificates/purity/astra-dec02/lower';sys.path.insert(0,str(B));import local as L
import verify_mult as V
from flint import arb,acb,acb_poly,ctx
from contextlib import contextmanager
ms=[1,11,12,13,14,15,17,18];DG=10**15;SMALL='914576db6685dc76d4f72fa9e21ebb29a8131e12760e9c7ccd9693f4367f2f31';TREE='8676aa1607980b8ed093d4ccc17c99fc6f70f053f0508886b8e3db00fb6a8f0a';SROWS='5b33728de58d7967bc151234ff98ccd31f4e29d434f036639149a84de7f27ace';SBOUND='f23810379df4c32a1a227540e144423e23d05a1ced3426132310daca43d36f95';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def verify_price(d,header,rec,detail,damage=None):
 """Collect ALL debits/credits per receiving interval as Python ints before testing them against true q.
 Each dyadic elementary cell is checked independently with both endpoint Arb balls plus M2*h^2/8.
 The conservative fixed-point trig table used to find rows is not trusted or needed here.
 """
 assert rec['kernel']==d['source_reference'] and rec['old']==d['rebate']==detail['old_rebate'] and rec['direction_order']==[1,-1];cd=d['leaf'];w=F(header['omega']);aa=[F(z) for z in cd['alpha']] if 'd' in cd else [F(a)-F(b) for a,b in zip(cd['ap'],cd['a'])];bb=list(map(F,cd['beta']));P=rec['P'];A=rec['A'];P0=rec['min_grid'];assert type(P)==type(P0)==type(A)==int and P>0 and A>0 and P0%P==0 and P0>=P and len(rec['allocations'])==2 and len(bb)==len(aa)==header['N'];ctx.prec=132;ctx.threads=1
 mh=V.q2arb(sum((k*w)**2*(abs(a)+abs(b)) for k,(a,b) in enumerate(zip(aa,bb),1))/(8*P0*P0));poly=acb_poly([acb(0)]+[acb(V.q2arb(a),-V.q2arb(b)) for a,b in zip(aa,bb)]);kap=V.q2arb(F(cd['kappa']));total=0;claims=[];mcounts=[];maxlag=0
 for sign,rows,gi in zip([1,-1],rec['allocations'],rec['direction_integer_totals'],strict=True):
  cap=defaultdict(int);minus=defaultdict(int);direction_total=0;assert len(rows)==detail['plus_direction_rows' if sign==1 else 'minus_direction_rows']
  if damage=='overdraw' and sign==1: rows[0][3]+=P*A
  for (k,a,b,e) in rows:
   assert all(type(t)==int for t in (k,a,b,e)) and k>=2 and 0<=a<2*P and 0<=b<2*P and e>0
   t=(k-1)*a+b;assert t+k<=2*P;minus[a]+=k*(k-1)*e;minus[b]+=k*e
   for v in range(t,t+k):cap[v]+=e
   direction_total+=k*e;maxlag=max(maxlag,k)
  assert not set(minus)&set(cap) and sum(cap.values())==direction_total
  @lru_cache(None)
  def value(t):return kap+poly(acb(0,V.q2arb(sign*w*t/P0)).exp()).real
  sub=P0//P;queried=0
  for budget,pn in ((cap,1),(minus,-1)):
   for i,used in budget.items():
    required=V.q2arb(F(used,A))+mh
    for t in range(i*sub,(i+1)*sub+1):
     assert pn*value(t)>=required,('sign-budget overdraw',sign,pn,i,t,used);queried+=1
  assert direction_total==gi; claims.append([len(minus),len(cap),queried]);mcounts.append(sum(a!=b for _,a,b,_ in rows));total+=direction_total
 D=F(total,P*A);assert D==F(detail['new_rebate'])==F(rec['denominator_rebate'])>F(d['rebate']) and D<F(d['mass_ceiling'],DG);return D,{'certified_rebate':str(D),'gain':str(D-F(d['rebate'])),'direction_budget_cells_and_endpoint_checks':claims,'mixed_rows_per_direction':mcounts,'largest_k_used':maxlag}

@contextmanager
def capture():
 old=V.Trig.upper; vals=[]
 def go(self,*args,**kw):
  up,n=old(self,*args,**kw)
  if kw.get('positive_part'):vals.append(up)
  return up,n
 V.Trig.upper=go
 try:yield vals
 finally:V.Trig.upper=old

def check_nu(cd,box,env,n,u):
 assert type(n)==type(u)==int and n>0 and u>0
 with capture() as vals:ok,lb=V.check_leaf(cd,box,env)
 assert ok and len(vals)==1 and lb>=V.q2arb(F(n,DG)) and vals[0]<=V.q2arb(F(u,DG));return {'numerator_floor':n,'positive_mass_ceiling':u,'unit_denominator':DG}

def run(doc,extra_fresh=False,damage=None):
 st=time.monotonic();s=L.checked(B/'small-final.json',SMALL);tree=L.checked(L.C/'full-066.json',TREE);struct=L.checked(B.parent/'structure/bound.json',SBOUND);assert doc['baseline_small_sha256']==SMALL and doc['full_tree_sha256']==s['source_sha256']==TREE and s['structure_price_rows_sha256']==struct['price_rows_sha256']==SROWS and sha(L.M/'verify_mult.py')=='b5d3f5ce9b167cdb3619e6880950b8d11f2b3f60ed72efe0062d88441ed63410'; assert F(s['strict_old_uniform_margin'])==F('2.0037e-7') and s['structure_margin_hashes']==struct['margin_receipts_sha256'];base_margin=F(s['strict_old_uniform_margin']);mm={};dd={p:(F(u),F(d)) for p,u,d,_ in L.checked(B.parent/'structure/price-rows.json',SROWS)};target=F(doc['target']);don=s['source_donors'];rows={}
 for nm,h in s['structure_margin_hashes'].items():
  rr=L.checked(B.parent/'structure'/nm,h);assert rr['denominator']==DG and rr['price_sha256']==SROWS and rr['source_sha256']==TREE
  for p,v in rr['records']:assert p not in mm;mm[p]=F(v,DG)
 for r in s['extra_denominator_prices']:
  p=r['path'];u,d=dd[p];dd[p]=(u,max(d,F(r['D'])))
 assert sha(L.M/'verify_mult_iv.py')=='0ecc19738c86bde2edbc745b7abc2f866e64bd557292a3de7872cb754271ed63'
 for k,h in enumerate(s['old_mpmath_replay_sha256']):assert sha(L.C/f'full-066.iv-part{k}.log')==h
 donors_q=[];envs={};tested=set();new_ds={};new_summary={};fresh=[]
 def env(key):
  head=tree if key=='orig' else s['new_headers'][key];V.PREC_GRAM=2048 if head['N']>=36 else 1024
  if key not in envs:envs[key]=L.init(head,0)
  return envs[key]
 # Independently price only new explicit flows; direction signs are NEVER cross-charged.
 for j,ddoc in doc['refined_donor_prices'].items():
  i=int(j);assert j==str(i) and 0<=i<len(don);d=don[i];head=tree if d['header']=='orig' else s['new_headers'][d['header']];fname=ddoc['allocation_file'];assert Path(fname).name==fname;rec=L.checked(W/fname,ddoc['sha256']);assert rec['donor']==i;D,receipt=verify_price(d,head,rec,ddoc,damage);new_ds[i]=D;new_summary[j]=receipt
 # The old baseline itself was replayed at its SHA; all changed flow kernels have fresh integrals.
 # Optionally also replay all 75 old/new source numerators selected by the changed cuts.
 selected=set(new_ds)
 if extra_fresh:selected.update(a[0] for x in doc['overlay'].values() if x[0]=='cuts' for a in x[1]);
 def readbox(d):return {int(m):tuple(map(F,x)) for m,x in d['source_box'].items()}
 for j,i in enumerate(sorted(selected)):
  d=don[i];b=readbox(d);h=d['header'];head=tree if h=='orig' else s['new_headers'][h];mapping=d['pinned_mode_indices'];assert len(mapping)==len(ms) and all(F(head['omega'])*k==2*m for k,m in zip(mapping,ms));got=check_nu(d['leaf'],{k:b[m] for k,m in zip(mapping,ms)},env(h),d['numerator_floor'],d['mass_ceiling']);fresh.append(i)
  if str(i) in new_summary:new_summary[str(i)].update(got)
  if (j+1)%10==0 or j==len(selected)-1:print(f'[{j+1}/{len(selected)}] fresh donor integrals: {time.monotonic()-st:.1f}s',flush=True)
 # Work with UNEXPANDED slack: at a receiving endpoint x and sign s, evaluate
 # nu*s*x - min(nu*l,nu*u) - mu/4*(s*x-l)*(s*x-u). No reduced-coefficient file, floats or LP.
 def mkrow(i):
  d=don[i];den=F(d['mass_ceiling'],DG)-new_ds.get(i,F(d['rebate']));assert d['denominator']==DG and den>0;h=tree if d['header']=='orig' else s['new_headers'][d['header']]; b=readbox(d);cd=d['leaf'];ls=[]
  for k,m in zip(d['pinned_mode_indices'],ms,strict=True):
   assert F(h['omega'])*k==2*m
   for offset,muk,nuk in ((0,'muE','nuE'),(2,'muO','nuO')):
    lo,hi=b[m][offset:offset+2];mu=F(cd[muk if 'd' in cd else 'ap'][k-1]);nu=F(cd[nuk][k-1]);assert mu>=0 and hi>=lo;ls.append((lo,hi,mu/(4*den),nu/den,min(nu*lo,nu*hi)/den))
  return F(d['numerator_floor'],DG)/den,ls
 coeff=[mkrow(i) for i in range(len(don))]
 @lru_cache(maxsize=200000)
 def slack(i,k,x):
  l,h,mu,nu,m=coeff[i][1][k];return nu*x-m-mu*(x-l)*(x-h)
 def cut(weights,box):
  assert len(weights)>0 and all(type(i)==int and 0<=i<len(coeff) and se in (-1,1) and so in (-1,1) and type(w)==int and w>=0 for i,se,so,w in weights);den=sum(w for *_,w in weights);v=sum(w*coeff[i][0] for i,_,__,w in weights);assert den>0
  for k,(m,t) in enumerate((m,t) for m in ms for t in (0,2)):
   v+=min(sum(w*slack(i,k,x*(se if t==0 else so)) for i,se,so,w in weights) for x in box[m][t:t+2]);
  return v/den
 def overlay(rr,b,r,leaf,direct_now):
  if rr[0]=='cuts':return cut(rr[1],b)
  assert rr[0]=='direct' and len(rr)==3;_,n,u=rr;assert type(n)==type(u)==int and F(u,DG)>r
  if direct_now:check_nu(leaf,b,env('orig'),n,u)
  return F(n,DG)/(F(u,DG)-r)
 roots=list(L.walk(tree));assert len(roots)==doc['leaves']==7822 and doc['new_splits']==0 and set(p for p,*_ in roots)==set(dd);vals=[];c=Counter();kc={int(k):q for k,q in doc['key_leaves'].items()};seen=set();extra_direct=[]
 if damage=='raise-target':target=F('0.3807')
 for k,(p,node,b) in enumerate(roots):
  u,r=dd[p];assert 0<=r<u;lb=(F('0.38066')*u+max(base_margin,mm.get(p,0)))/(u-r);kind='best inherited'
  if p in doc['overlay']:
   rr=doc['overlay'][p];lb=overlay(rr,b,r,node['leaf'],True);kind='new '+rr[0];seen.add(p)
   if rr[0]=='direct':extra_direct.append(k)
  elif p in s['overlay']:lb=max(lb,overlay(s['overlay'][p],b,r,node['leaf'],False))
  if k in kc:
   t=kc[k];j=t['donor'];assert t['path']==p and t['source_reference']==don[j]['source_reference'] and doc['overlay'][p]==['cuts',[[j,1,1,1]]] and lb==F(t['single_cut_lower']) and t['numerator_floor']==don[j]['numerator_floor'] and t['positive_mass_ceiling']==don[j]['mass_ceiling'] and t['unit_denominator']==DG and t['old_rebate']==don[j]['rebate'] and F(t['new_rebate'])==new_ds[j] and F(t['headroom_over_target'])==lb-F(doc['target']);kind='new singleton'
  assert lb>=target,(k,p,'leaf below goal',lb,target);c[kind]+=1;vals.append((lb,k,p));
  if (k+1)%2000==0:print(f'[{k+1}/{len(roots)}] tree exact endpoints: {time.monotonic()-st:.1f}s',flush=True)
 worst,i,p=min(vals);assert seen==set(doc['overlay']) and str(worst)==doc['global_lower_exact'] and doc['weakest_leaf_index']==i and doc['weakest_path']==p and doc['decimal_lower_floor14']==f'{(worst*10**14).__floor__():014d}' and doc['counts']==dict(c)
 return {'proof':'GLOBAL VERIFIED','global_lower_exact':str(worst),'decimal_floor14':'0.'+doc['decimal_lower_floor14'],'leaves':len(vals),'no_new_splits':True,'weakest_leaf_index':i,'target':str(target),'key_leaves':doc['key_leaves'],'new_prices':new_summary,'fresh_donor_ids':fresh,'new_direct_indices':extra_direct,'counts':dict(c),'certificate_sha256':sha(W/'certificate.json'),'baseline_small_sha256':SMALL,'seconds':time.monotonic()-st}
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--fresh-selected',action='store_true');a.add_argument('--damage',choices=['overdraw','raise-target']);a.add_argument('--receipt');o=a.parse_args();doc=json.loads((W/'certificate.json').read_bytes());r=run(doc,o.fresh_selected,o.damage);print(r['proof'],r['global_lower_exact'],r['decimal_floor14'],'leaves',r['leaves'],'fresh donors',len(r['fresh_donor_ids']),'direct',len(r['new_direct_indices']),'elapsed',round(r['seconds'],2),flush=True)
 if o.receipt:(W/o.receipt).write_text(json.dumps(r,indent=1)+'\n')
