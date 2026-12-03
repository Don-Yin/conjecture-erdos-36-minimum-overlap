"""Rebuild both Dec03 witnesses on a common dyadic partition. No floating arithmetic or solver.
Reuse only SHA-pinned old certified integrals/prices. Reconstruct and compare two independent
components of the old two-boxes certificate (portable sources and certified joint receipt floors).
"""
if not __debug__: raise RuntimeError('assertions required')
import os, sys, json, hashlib, time
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from pathlib import Path
W=Path(__file__).resolve().parent
E=Path(os.environ.get('ERDOS36_EXPERIMENT_DIR',str(Path.cwd()/'experiments/exp_002_erdos36_overlap'))).resolve()
P=E/'.results/certificates/purity'; OLD=P/'astra-dec02'; L=OLD/'lower'; S=OLD/'structure'; D=P/'astra-dec03'; B=D/'two-boxes'; G=D/'lag-prices'; V=P/'multiplier-066'; MS=(1,11,12,13,14,15,17,18); U=10**15; DEC=10**14; T=F(380670,10**6)
HASH={'tree':'8676aa1607980b8ed093d4ccc17c99fc6f70f053f0508886b8e3db00fb6a8f0a','small':'914576db6685dc76d4f72fa9e21ebb29a8131e12760e9c7ccd9693f4367f2f31','joint':'a8593bab9a49a9cf3c04793686fe2aefae597dc944b6b65cf6b5316545e128e6','struct':'f23810379df4c32a1a227540e144423e23d05a1ced3426132310daca43d36f95','split':'c9aa98efe130d35cc3b2ce0f880966b0349f43854a93e36d51444513c1fe998c','portable':'825a8d832a5f9a28c1ac15c48c06d379eccbb68127b437d15331140ee40468ba','lag':'71a17b4801a851b1993e99da26978b9cc52383042acfbe695187b80f4f5e746f','bracket':'cc2c8d3c972dd5c65d49a0c4536e950d324d834580a5fecd5e7ebf8f5600ae67','lag-replay':'c2380c20c7e2c08e5c77c3e36d57283e452d25f3b589f790cf4b213967da2c1e'}
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ck(p,h):
 a=p.read_bytes();assert hashlib.sha256(a).hexdigest()==h,('hash mismatch',p);return json.loads(a)
def put(n,x):
 p=W/n;tmp=p.with_name(p.name+'.tmp');tmp.write_text(json.dumps(x,indent=1,default=str)+'\n');tmp.replace(p)
def halves(b,j,x=None):
 assert type(j)==int and 0<=j<16;l,h=b[j];x=(l+h)/2 if x is None else F(x);assert l<x<h,'not an interior rational split';return [(*b[:j],ends,*b[j+1:]) for ends in ((l,x),(x,h))]
def box(raw):
 assert {int(k) for k in raw}==set(MS);return tuple(tuple(map(F,raw[str(m)][a:a+2])) for m in MS for a in (0,2))
def walk(d):
 b0=box(d['root']);assert all((l,h)==((0,2) if j<2 else (-2,2)) for j,(l,h) in enumerate(b0));stack=[('',d['tree'],b0)];ret=[]
 while stack:
  p,n,b=stack.pop();assert not n.get('window');
  if 'leaf'in n:ret.append((p,n['leaf'],b));continue
  m,t=n['split'];assert m in MS and t in 'EO';j=2*MS.index(m)+'EO'.index(t);l,h=halves(b,j);stack.extend([(p+'1',n['hi'],h),(p+'0',n['lo'],l)])
 assert len(ret)==len({p for p,n,b in ret})==7822;return ret
class Base:
 def __init__(self):
  self.br=ck(D/'bracket.json',HASH['bracket']);self.seed=ck(V/'full-066.json',HASH['tree']);self.small=ck(L/'small-final.json',HASH['small']);self.joint=ck(L/'joint-phasel.json',HASH['joint']);self.port=ck(B/'portable-frozen.json',HASH['portable']);self.split=ck(B/'split-certificate.json',HASH['split']);self.lag=ck(G/'certificate.json',HASH['lag']);self.roots=walk(self.seed);self.extras={};self.ds=self.small['source_donors'];self.ref={tuple(z['source_reference']):i for i,z in enumerate(self.ds)}
  self.splits={r['index']:r for r in self.split['parents']};self.jworst={i:F(z) for i,p,z,_,k in self.joint['worst_50']};self.prices={int(k):F(x['new_rebate']) for k,x in self.lag['refined_donor_prices'].items()};self.portable=self.port['witnesses'];self.c0=F(self.br['lower_exact']);assert self.c0==F(self.split['new_global_lower_exact']);assert self.split['small_sha256']==self.port['small_sha256']==self.lag['baseline_small_sha256']==HASH['small'] and self.split['seed_sha256']==self.lag['full_tree_sha256']==HASH['tree']; checked_lag=ck(G/'parent-replay.json',HASH['lag-replay']);assert checked_lag['proof']=='GLOBAL VERIFIED' and checked_lag['global_lower_exact']==self.lag['global_lower_exact'] and checked_lag['certificate_sha256']==HASH['lag'];assert ck(B/'parent-replay.json',self.br['replay_sha256']['two-boxes/parent-replay.json'])['exact_bound']==self.br['lower_exact'];assert all(sha(G/x['allocation_file'])==x['sha256'] for x in self.lag['refined_donor_prices'].values());assert set(self.splits)=={539,4015}
  st=ck(S/'bound.json',HASH['struct']);assert self.small['structure_price_rows_sha256']==st['price_rows_sha256'] and self.small['structure_margin_hashes']==st['margin_receipts_sha256'];self.dd={p:(F(v),F(d)) for p,v,d,_ in ck(S/'price-rows.json',st['price_rows_sha256'])};self.mm={};assert set(self.dd)=={x[0] for x in self.roots}
  for fn,h in st['margin_receipts_sha256'].items():
   rr=ck(S/fn,h);assert rr['source_sha256']==HASH['tree'] and rr['price_sha256']==st['price_rows_sha256'] and rr['denominator']==U
   for p,v in rr['records']:assert p not in self.mm;self.mm[p]=F(v,U)
  for row in self.small['extra_denominator_prices']:
   p=row['path'];v,d=self.dd[p];self.dd[p]=v,max(d,F(row['D']))
  for k,h in enumerate(self.small['old_mpmath_replay_sha256']):assert sha(V/f'full-066.iv-part{k}.log')==h
 @lru_cache(None)
 def base(self,p):
  u,d=self.dd[p];assert 0<=d<u;return (F('0.38066')*u+max(F('0.00000020037'),self.mm.get(p,0)))/(u-d)
 @lru_cache(None)
 def co(self,i,improved):
  d=self.ds[i] if i<len(self.ds) else self.extras[i];return self.buildpoly(d,self.prices.get(i,F(d['rebate'])) if improved else F(d['rebate']))
 def buildpoly(self,d,reb):
  hd=self.seed if d['header']=='orig' else self.small['new_headers'][d['header']];n,u=d['numerator_floor'],d['mass_ceiling'];assert type(n)==type(u)==int and d['denominator']==U and n>0 and 0<=reb<F(u,U);mass=F(u,U)-reb; b=box(d['source_box']);lf=d['leaf'];c=F(n,U);a=[];q=[];ids=d['pinned_mode_indices'];assert len(ids)==8
  for j,(l,h) in enumerate(b):
   k=ids[j//2];assert 1<=k<=hd['N'] and k*F(hd['omega'])==2*MS[j//2] and l<=h;t='EO'[j%2];mu=F(lf['mu'+t if 'd'in lf else 'ap'][k-1]);nu=F(lf['nu'+t][k-1]);assert mu>=0;c-=min(nu*l,nu*h)+mu*l*h/4;a.append(nu+mu*(l+h)/4);q.append(-mu/4)
  return tuple(v/mass for v in (c,*a,*q))
 @lru_cache(maxsize=20000)
 def comb(self,rays,improved):
  assert len(rays)>0;w0=0;q=[F(0)]*33
  for i,se,so,w in rays:
   assert type(i)==int and (0<=i<len(self.ds) or i in self.extras) and se in (-1,1) and so in (-1,1) and type(w)==int and w>0,'invalid signed kernel or weight';v=self.co(i,improved);q[0]+=w*v[0];w0+=w
   for j in range(16):q[1+j]+=w*(se,so)[j%2]*v[1+j];q[17+j]+=w*v[17+j]
  return tuple(v/w0 for v in q)
 def mix(self,rays,b,improved=True):
  q=self.comb(tuple(tuple(r) for r in rays if r[-1]!=0),improved);return q[0]+sum(min(l*(q[j+1]+l*q[j+17]),h*(q[j+1]+h*q[j+17])) for j,(l,h) in enumerate(b))
 def direct(self,p,n,u):
  r=self.dd[p][1];assert type(n)==type(u)==int and F(u,U)>r and n>0;return F(n,U)/(F(u,U)-r)
 def record(self,p,b,row,improved):
  if row[0]=='cuts':return self.mix(row[1],b,improved)
  assert row[0]=='direct';return self.direct(p,*row[1:])
 def lagval(self,p,b):
  row=self.lag['overlay'].get(p)
  if row is not None:return self.record(p,b,row,True)
  row=self.small['overlay'].get(p);z=self.base(p);return z if row is None else max(z,self.record(p,b,row,True))
 def portableval(self,i,p,b):
  row=self.portable.get(p)
  if row is None:
   a=self.small['overlay'].get(p);return self.base(p) if a is None else self.record(p,b,a,False)
  assert row['i']==i
  if 'cuts'in row:z=self.mix(row['cuts'],b,False)
  elif 'direct'in row:z=self.direct(p,*row['direct'])
  else:
   assert row['standalone'] and i==2224;d=self.port['standalone_kernel_for_2224'];z=F(d['numerator_floor'],U)/(F(d['mass_ceiling'],U)-F(d['rebate']))
  assert z==F(row['lower']);return z
 def jointval(self,i,p,b):
  pp,pr,v=self.joint['leaf_proofs'][i];assert pp==p and type(v)==int;z=F(v,DEC);# For unsubsumed historical witnesses retain their certified truncated rational receipt.
  if i in self.jworst:return self.jworst[i], 'exact/worst_50'
  if pr[0]=='source-margin':vz=self.base(p)
  elif pr[0]=='transfer':
   rr=[]
   for k,w in pr[1]:
    ref=self.joint['cuts'][k];idx=self.ref.get(tuple(ref[:-2]));
    if idx is None:return z,'certified-floor14'
    rr.append([idx,*ref[-2:],w])
   vz=self.mix(rr,b,False)
  else:
   assert pr[0]=='direct';return z,'certified-floor14'
  # A historically usable price is not necessarily present in the compact library. Never claim
  # identity when the reconstruction does not give the known rounded value.
  if int(vz*DEC)!=v:return z,'certified-floor14'
  return vz,'exact/reconstructed'
 def common(self):
  """Each cell stores its independent old witnesses on its OWN receiving endpoints."""
  cells=[];lagorig=[];two=[];nport=[]
  for i,(p,n,b) in enumerate(self.roots):
   lag=self.lagval(p,b);lagorig.append((lag,i));out=[]
   if i in self.splits:
    x=self.splits[i];assert x['coordinate']==[15,'E'] and x['path']==p and str(sum(b[10])/2)==x['midpoint'];bs=halves(b,10)
    for bi,side in enumerate(('lo','hi')):
     child=x['children'][side];bc=bs[bi];assert tuple(map(F,child['endpoints']))==bc[10];tz=self.mix(child['weighted_kernel_ids'],bc,False);assert tz==F(child['exact_lower']);lg=self.lagval(p,bc);assert lg>=lag;out.append((f'{i}:{side}',bc,tz,lg,'split-direct-endpoint',tz))
   else:
    pt=self.portableval(i,p,b);v,kind=self.jointval(i,p,b);tz=max(pt,v);out.append((str(i),b,tz,lag,kind if v>=pt else 'portable',pt));nport.append((pt,i))
   for key,bc,tz,lg,src,pz in out:
    two.append((tz,key));cells.append((key,i,p,bc,tz,lg,src,pz))
  assert len(cells)==7824 and min(nport)[0]==self.c0 and min(two)[0]==self.c0 and min(lagorig)==(F(self.lag['global_lower_exact']),self.lag['weakest_leaf_index']);return cells

def census(base):
 st=time.monotonic();cells=base.common();rows=[];ranks=[];byn={}
 for key,i,p,b,tz,lz,src,pz in cells:
  z=max(tz,lz);a={'cell':key,'original':i,'tree_path':p,'two_boxes':str(tz),'two_origin':src,'two_portable':str(pz),'lag_prices_on_cell':str(lz),'union':str(z),'gap_to_0.380670':str(max(T-z,0)),'floor14':int(z*DEC)};rows.append(a);ranks.append((z,key,a));byn[key]=a
 ranks.sort();weak=[x[-1] for x in ranks if x[0]<T];keys=['3510','3687','539:lo','539:hi','4015:lo','4015:hi'];ans={'target':str(T),'original_global':str(base.c0),'union_exact':str(ranks[0][0]),'strict_gain':str(ranks[0][0]-base.c0),'partitions':len(rows),'target_misses':len(weak),'specified_six_cells':{k:byn[k] for k in keys},'sorted_misses':weak,'sha256':HASH};put('common-census.json',ans);print(f'[{len(rows)}/{len(rows)}] common union floor14 {int(ranks[0][0]*DEC)}; target short {len(weak)}. {time.monotonic()-st:.1f}s');print('lowest',[(x[1],int(x[0]*DEC)) for x in ranks[:32]],flush=True);return ans,cells
if __name__=='__main__': census(Base())
