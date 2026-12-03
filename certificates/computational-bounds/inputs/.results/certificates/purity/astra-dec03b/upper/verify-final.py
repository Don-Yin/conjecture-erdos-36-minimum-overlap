"""Portable final evidence. Put this, replay.py, jump-replay.py, and the single full table in one directory. Run in the conjectures environment: python -B verify-final.py refit-hend.json [OUTPUT]. No search imports, files, saved scores, or external services. Only gmpy2, NumPy, and the standard library."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import gcd
from decimal import Decimal,localcontext
import json,runpy,sys
here=Path(__file__).resolve().parent
previous='24483899908201718038438742431130231928269242144754196015402265621543/64286566223152027037897545808608741635805080272358575650140713910272'

def run(path):
 fr=runpy.run_path(str(here/'replay.py'));jr=runpy.run_path(str(here/'jump-replay.py'));fr['small']();z,D,K,offsets,H=fr['load'](path);n=z['base_cells'];assert n==len(H[0]) and len(H)==3 and len(offsets)==3 and 0<offsets[1]<offsets[2]<K
 # Negative controls for two distinct classes of invalid input (weighted mass vs height box) plus an explicit direct expanded-grid comparison on all signed shifts.
 q=[[2,5],[3,4],[1,6]];ds,rows,_=fr['matrix'](q,7,5,[0,1,4]);jj=jr['independent'](q,7,5,[0,1,4]);a=fr['report'](q,7,5,[0,1,4]);assert jj['all_event_digest']==a['all_event_digest'];flat=[2,3,3,3,1,5,4,4,4,6];allv=[sum(h*(7-flat[i-s]) for i,h in enumerate(flat) if 0<=i-s<len(flat)) for s in range(-len(flat),len(flat)+1)];assert int(jj['integer_peak'])==max(allv)
 for bad in ([[2,5],[3,4],[2,6]],[[2,5],[-1,8],[1,6]]):
  for f in (fr['report'],jr['independent']):
   try:f(bad,7,5,[0,1,4])
   except AssertionError:continue
   raise ValueError('malformed table was accepted')
 def replay(H,D,offs):
  r=fr['report'](H,D,K,offs);j=jr['independent'](H,D,K,offs)
  for key in ('exact_upper','upper_ceil18','integer_peak','physical_argmax','argmax_ticks','physical_mass','mass_tick_height','height_box_ticks','all_signed_event_superset_count','all_event_digest'):assert r[key]==j[key],key
  assert j['every_actual_knot_difference_scored'] and j['every_peak_directly_swept'] and j['terminal_slope_and_value_zero'];return r,j
 forward,jumps=replay(H,D,offsets);assert z['exact_upper']==forward['exact_upper']
 # Collapse the final two pieces while keeping the first piece. Verify ALL old-cell means by cross multiplying, then independently verify this control on all of its signed knot differences.
 A,B=offsets[1:];M=D*(K-A);C=[[x*(K-A) for x in H[0]],[(B-A)*m+(K-B)*l for m,l in zip(H[1],H[2])]];g=gcd(M,*C[0],*C[1]);M//=g;C=[[x//g for x in row] for row in C];assert all(M*e==D*x and M*((B-A)*m+(K-B)*l)==D*(K-A)*y for e,m,l,x,y in zip(*H,*C)); cf,cj=replay(C,M,[0,A]);p=F(previous);v=F(forward['exact_upper']);c=F(cf['exact_upper']);assert v<c<p;gain=p-v;cg=c-v
 with localcontext() as ctx:
  ctx.prec=65;display=lambda a:str(Decimal(a.numerator)/Decimal(a.denominator));df=display(v);dg=display(gain);dc=display(cg)
 return {'type':'strict single-profile upper bound on Erdos #36; no equality/lower-bound claim','table':Path(path).name,'table_sha256':sha256(Path(path).read_bytes()).hexdigest(),'previous_exact':str(p),'exact_upper':str(v),'upper_round_up_18':'0.'+forward['upper_ceil18'],'display_only_decimal':df,'gain_from_previous_exact':str(gain),'display_only_gain_from_previous':dg,'density_support':'[0,2], f and g=1-f both zero outside it','mass_and_complement_mass':'1','range':'[0,1]','first_piece_reference_A_over_K':str(F(A,K)),'new_end_piece_width_fraction_of_cell':str(F(K-B,K)),'centered_signed_difference_offsets_in_ticks':forward['all_centered_difference_offsets'],'every_actual_signed_difference_covered':True,'two_exact_algorithms_all_scores_match':True,'full_event_digest':forward['all_event_digest'],'all_signed_candidate_shifts':forward['all_signed_event_superset_count'],'distinct_actual_signed_knot_differences':jumps['actual_signed_knot_differences'],'physical_peak_shifts':forward['physical_argmax'],'physical_peak_direct_interval_sweep':True,'cells_with_actual_new_end_breakpoint':sum(m!=l for m,l in zip(*H[1:])),'cells_with_three_distinct_heights':sum(len({e,m,l})==3 for e,m,l in zip(*H)),'preserved_means_in_removal_control':n,'collapsed_same_means_exact_upper':str(c),'collapsed_same_means_minus_new':str(cg),'display_only_control_minus_new':dc,'new_shape_share_of_total_gain':str(cg/gain),'control_all_event_digest':cf['all_event_digest'],'control_actual_signed_differences':cj['actual_signed_knot_differences'],'negative_mass_and_box_controls':True,'small_direct_expanded_control':True,'forward_integer':forward,'independent_jump_integer':jumps,'control_forward_integer':cf,'control_jump_integer':cj}
if __name__=='__main__':
 r=run(sys.argv[1]);out=json.dumps(r,indent=1)+'\n';
 if len(sys.argv)>2:Path(sys.argv[2]).write_text(out)
 print(r['exact_upper'],r['upper_round_up_18'],r['full_event_digest'])
