"""Independent exact box arithmetic for NEW signed integer rays, plus hash-pinned old coverage.
Run from the repository root. No scipy/linprog/search modules. Optional --fresh performs the
Arb source integral on every extra seed row AND checks the three Dec03 flows from cell budgets.
"""
from cover_base import *
from collections import defaultdict
import argparse, copy

def oldbox(b):return {m:(*b[2*j],*b[2*j+1]) for j,m in enumerate(MS)}
def extra_seed(a,i,r):
 p,n,b=a.roots[i];assert r['path']==p and type(r['num'])==type(r['den'])==int and r['den']>0 and r['num']>0;return {'header':'orig','source_reference':['old','base',p],'source_box':{str(m):v for m,v in oldbox(b).items()},'pinned_mode_indices':list(MS),'leaf':n,'numerator_floor':r['num'],'mass_ceiling':r['den'],'denominator':U,'rebate':str(a.dd[p][1]),'rebate_kind':'structural'}
class Replay:
 def __init__(self,base,doc,extra_sources=True):
  self.a=base;self.doc=doc;self.new={int(i):extra_seed(base,int(i),r) for i,r in doc.get('extra_seed_sources',{}).items()};self.arch={int(i):r for i,r in doc.get('extra_archived_sources',{}).items()};assert all(i>=20000 and d['header'] in {'orig',*base.small['new_headers']} and d['rebate_kind'] in ('computed','default+outer-pair') and F(d['rebate'])>=0 for i,d in self.arch.items());self.more={**self.arch,**{10000+i:r for i,r in self.new.items()},8000:base.port['standalone_kernel_for_2224']};self.used=set();self.cells={k:(i,p,b,tz,lg,s,pz) for k,i,p,b,tz,lg,s,pz in base.common()};self.used_evidence=Counter()
 @lru_cache(None)
 def source(self,i):
  a=self.a;assert (type(i)==int and 0<=i<len(a.ds)) or i in self.more,'unknown kernel';d=a.ds[i] if i<len(a.ds) else self.more[i];assert d['denominator']==U;head=a.seed if d['header']=='orig' else a.small['new_headers'][d['header']];mass=F(d['mass_ceiling'],U)-a.prices.get(i,F(d['rebate']));assert mass>0;lf=d['leaf'];bs=box(d['source_box']);rr=[]
  for j,(lo,hi) in enumerate(bs):
   m=MS[j//2];k=d['pinned_mode_indices'][j//2];assert F(head['omega'])*k==2*m;t='EO'[j%2];v=F(lf['nu'+t][k-1]);u=F(lf['mu'+t if 'd'in lf else 'ap'][k-1]);assert u>=0 and hi>=lo;rr.append((lo,hi,v/mass,min(v*lo,v*hi)/mass,u/(4*mass)))
  return F(d['numerator_floor'],U)/mass,rr
 @lru_cache(maxsize=400000)
 def slack(self,i,j,x):
  lo,hi,v,v0,u=self.source(i)[1][j];return v*x-v0-u*(x-lo)*(x-hi)
 def score(self,rows,b,planes=()):
  den=0;num=0;terms=[[F(0),F(0)] for _ in range(16)];assert len(rows)>0
  for i,se,so,w in rows:
   assert type(i)==type(se)==type(so)==type(w)==int and se in (-1,1) and so in (-1,1) and w>0,'invalid signed ray or nonpositive weight';c,_=self.source(i);self.used.add(i);den+=w;num+=w*c
   for j,(l,h) in enumerate(b):
    sign=(se,so)[j%2];terms[j][0]+=w*self.slack(i,j,sign*l);terms[j][1]+=w*self.slack(i,j,sign*h)
  if planes:
   from moment_geometry import parse_plane,support
   for name,wn,wd in planes:
    assert type(wn)==type(wd)==int and wn>0 and wd>0,'invalid support multiplier';v=parse_plane(name);s=F(wn,wd)*den;num-=s*support(v)
    for j,(l,h) in enumerate(b):terms[j][0]+=s*v[j+1]*l;terms[j][1]+=s*v[j+1]*h
  return (num+sum(min(a,b) for a,b in terms))/den
 def tree(self,n,b,z,cell,tr,ls,active):
  if 'empty_axis'in n:
   from moment_geometry import clip,void
   assert set(n)=={'empty_axis'} and type(n['empty_axis'])==int and void(clip(b))==n['empty_axis'],'nonempty box';ls.append((F(1),cell,tr));return
  if 'rays'in n:
   if 'support'in n:
    from moment_geometry import clip,void
    assert set(n)=={'rays','exact','support'};b=clip(b);assert void(b) is None;planes=n['support']
   else:assert set(n)=={'rays','exact'},'unknown fields on ray leaf';planes=()
   zz=self.score(n['rays'],b,planes);assert zz==F(n['exact']),('ray claim',cell,tr,zz,n['exact']);ls.append((max(z,zz),cell,tr));active[tuple([cell,*tr])]=('ray' if zz>z else 'inherited');return
  if 'split'in n:
   assert set(n)=={'split','lo','hi'},'missing or extra necessary child';j,s=n['split'];l,h=halves(b,j,F(s));self.tree(n['lo'],l,z,cell,tr+'0',ls,active);self.tree(n['hi'],h,z,cell,tr+'1',ls,active);return
  assert n=={'inherit':True},'missing certificate leaf';ls.append((z,cell,tr));active[tuple([cell,*tr])]='inherit'
 def run(self,fresh=False,global_only_portable=False):
  doc=self.doc;a=self.a;start=time.monotonic();stage=doc['overlay'];assert set(stage)<=set(self.cells);assert doc['input_sha256']==HASH;ls=[];ac={};split_count=0;min_independent=[]
  for cell,(i,p,b,tz,lz,src,pz) in self.cells.items():
   both=max(tz,lz);z=max(pz,lz) if global_only_portable else both
   if cell not in stage:ls.append((z,cell,''));continue
   self.tree(stage[cell],b,z,cell,'',ls,ac)
  ls.sort();v,k,tr=ls[0];counts=Counter(c for _,c,_ in ls);short=[(z,c,r) for z,c,r in ls if z<T];out={'verdict':'GLOBAL VERIFIED','exact':str(v),'floor14':int(v*DEC),'strict_gain_over_dec03':str(v-a.c0),'target':str(T),'target_met':v>=T,'cells':len(ls),'input_cells':len(self.cells),'overlay_base_cells':len(stage),'new_bisections':len(ls)-len(self.cells),'limiting_cell':k,'limiting_child_path':tr,'sorted_missing_cells':[{'cell':c,'child':r,'lower':str(z),'gap':str(T-z)} for z,c,r in short],'below_target_count':len(short),'original_parents_with_misses':sorted({int(c.split(':')[0]) for _,c,r in short}),'new_ray_sources':sorted(self.used),'fresh_seed_count':0,'fresh_lag_prices':0,'portable_only_without_joint_rows':global_only_portable,'seconds':round(time.monotonic()-start,3)}
  if 'exact'in doc:assert F(doc['exact'])==v and doc['cells']==len(ls) and doc['limiter']==[k,tr] and doc['below_target']==len(short),'global minimum, coverage or target count mismatch'
  assert {i-10000 for i in self.used if 10000<=i<20000}==set(self.new) and {i for i in self.used if i>=20000}==set(self.arch),'unused/absent extra source'
  if fresh:self.audit(out)
  return out
 def audit(self,out):
  # Delta: fresh original or separately supplied new sources, fixed previous flows, all selected old
  # source integrals if specifically requested (all of the 600 old ones already replayed Dec02).
  a=self.a;sys.path.insert(0,str(L));import local as LL;import verify_mult as v
  cs=__import__('check-small');import importlib.util
  spec=importlib.util.spec_from_file_location('dec03_lag_replay',G/'verify.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
  envs={};st=time.monotonic();allold=bool(self.doc.get('fresh_old_sources',False));take=sorted(self.used | set(a.prices) if allold else {j for j in self.used if j>=8000}|set(a.prices));
  for j,x in enumerate(take):
   d=a.ds[x] if x<len(a.ds) else self.more[x];h=d['header'];head=a.seed if h=='orig' else a.small['new_headers'][h];v.PREC_GRAM=2048 if head['N']>=36 else 1024
   if h not in envs:envs[h]=LL.init(head,0)
   bx=box(d['source_box']);orig=oldbox(bx);kb={ii:orig[m] for ii,m in zip(d['pinned_mode_indices'],MS)};cs.calcn(d['leaf'],kb,envs[h],(d['numerator_floor'],d['mass_ceiling']),True)
   if x>=20000:
    from rebate import prices
    dshort=prices(d['leaf'],F(head['omega']));dout=0
    if d['rebate_kind']=='default+outer-pair':
     from tail_budget import tail
     dout=tail(d['leaf'],F(head['omega']),d['tail_grid']);assert dshort>=F(d['short_rebate']) and dout>=F(d['tail_rebate']) and F(d['short_rebate'])+F(d['tail_rebate'])==F(d['rebate'])
    assert dshort+dout>=F(d['rebate'])>=0,'uncertified auxiliary-kernel rebate'
   if 10000<=x<20000:
    ip=x-10000;pp,lf,b=a.roots[ip];assert d['leaf']==lf and d['source_reference']==['old','base',pp] and bx==b and F(d['rebate'])==a.dd[pp][1]
   if x in a.prices:
    rec=a.lag['refined_donor_prices'][str(x)];file=ck(G/rec['allocation_file'],rec['sha256']);dpr,_=mod.verify_price(d,head,file,rec);assert dpr==a.prices[x]
   if (j+1)%25==0 or j==len(take)-1:print(f'[{j+1}/{len(take)}] fresh same-kernel numerator and positive mass, {time.monotonic()-st:.1f}s',flush=True)
  out['fresh_seed_count']=len(self.new);out['fresh_archived_count']=len(self.arch);out['fresh_lag_prices']=len(a.prices);out['fresh_integral_kernel_ids']=take;out['fresh_seconds']=round(time.monotonic()-st,4)
def extract_seed_rows(overlay,ledger,archived=False):
 idx=set()
 def visit(node):
  if 'split'in node:visit(node['lo']);visit(node['hi'])
  elif 'rays'in node:idx.update((j if archived else j-10000) for j,_,__,___ in node['rays'] if (j>=20000 if archived else 10000<=j<20000))
 for row in overlay.values():visit(row)
 return {str(i):ledger[str(i)] for i in sorted(idx)}
def build(name,overlay,base=None):
 a=base or Base();doc={'theorem':'For every continuous-model balanced measurable profile, its maximum overlap is at least exact. On the common subdivision use the stronger independently certified old per-cell proof, supplemented by the explicit rational subtree and nonnegative signed donor weights. No profiles are averaged.','input_sha256':HASH,'overlay':overlay,'extra_seed_sources':extract_seed_rows(overlay,read(W/'source-addons.json')),'extra_archived_sources':extract_seed_rows(overlay,read(W/'archive-addons.json') if (W/'archive-addons.json').exists() else {},True)};r=Replay(a,doc).run();doc.update(exact=r['exact'],cells=r['cells'],limiter=[r['limiting_cell'],r['limiting_child_path']],below_target=r['below_target_count']);put(name+'-certificate.json',doc);put(name+'-replay.json',r);print(name,'GLOBAL VERIFIED',r['exact'],r['floor14'],'cells',r['cells'],'limiter',doc['limiter'],'target-open',r['below_target_count'],'sources',len(r['new_ray_sources']),flush=True);return doc,r
def negative(a,doc):
 def bad(node,kind):
  if kind=='missing-child' and 'split'in node:del node['hi'];return True
  if 'split'in node:return bad(node['lo'],kind) or bad(node['hi'],kind)
  if kind=='negative' and 'rays'in node:node['rays'][0][-1]=-1;return True
  return False
 out={}
 for k in ('negative','missing-child','raise-bound','overstate-count'):
  x=copy.deepcopy(doc)
  if k=='raise-bound':x['exact']=str(F(x['exact'])+F(1,10**14))
  elif k=='overstate-count':x['below_target']-=1
  else:
   if not any(bad(n,k) for n in x['overlay'].values()):out[k]='not applicable';continue
  try:Replay(a,x).run()
  except (AssertionError,ValueError) as e:out[k]='REJECTED: '+str(e)
  else:raise RuntimeError('accepted corruption: '+k)
 return out
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('certificate');p.add_argument('--fresh',action='store_true');p.add_argument('--fresh-selected',action='store_true');p.add_argument('--portable-no-joint',action='store_true');p.add_argument('--negative',action='store_true');p.add_argument('--report');o=p.parse_args();doc=read(W/o.certificate);base=Base();
 if o.fresh_selected:doc['fresh_old_sources']=True
 if o.portable_no_joint:
  doc=copy.deepcopy(doc);doc.pop('exact',None)
 if o.negative:r=negative(base,doc)
 else:r=Replay(base,doc).run(o.fresh or o.fresh_selected,o.portable_no_joint)
 if o.report:put(o.report,r)
 print(r.get('verdict','CONTROLS'),r.get('exact') or r,'target_open',r.get('below_target_count'),'cells',r.get('cells'),flush=True)
