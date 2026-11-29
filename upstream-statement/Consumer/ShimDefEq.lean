import Consumer.ShimRenamed
import FormalConjectures.ErdosProblems.«36»

/-!
# The published shim against the upstream module, inside one kernel environment

`Consumer.ShimRenamed` is the published `Overlap/FormalConjecturesDefs.lean` with its namespace
renamed from `Erdos36` to `ShimErdos36` and nothing else changed. It keeps the shim's four
Mathlib imports, so it is elaborated in the shim's own import context, while the upstream
module is elaborated with all of Mathlib in scope. The two contexts choose different instance
paths for the order on `ℤ` inside `Finset.Icc`, as `#shim_term_report` reports below for `M`.
Each `rfl` below is a kernel check that the differently elaborated terms are definitionally equal.
-/

namespace ShimDefEq

theorem overlap_eq : ShimErdos36.Overlap = Erdos36.Overlap := rfl

theorem maxOverlap_eq : ShimErdos36.MaxOverlap = Erdos36.MaxOverlap := rfl

theorem M_eq : ShimErdos36.M = Erdos36.M := rfl

theorem minOverlapQuotient_eq : ShimErdos36.MinOverlapQuotient = Erdos36.MinOverlapQuotient := rfl

/-- The one place where the compiled terms differ: the preorder on `ℤ` handed to `Finset.Icc`. -/
theorem int_preorder_paths_agree :
    (@PartialOrder.toPreorder ℤ (@SemilatticeInf.toPartialOrder ℤ
      (@Lattice.toSemilatticeInf ℤ instLatticeInt))) =
    (@PartialOrder.toPreorder ℤ (@ConditionallyCompletePartialOrderSup.toPartialOrder ℤ
      (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup ℤ
        (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder ℤ
          (@ConditionallyCompleteLinearOrder.toConditionallyCompleteLattice ℤ
            Int.instConditionallyCompleteLinearOrder))))) := rfl

/-- A third term for the same order: what instance search returns in this file, which is not a
`module` and therefore also sees the private instances of the modules it imports. -/
theorem int_preorder_consumer_path_agrees :
    (inferInstance : Preorder ℤ) =
    (@PartialOrder.toPreorder ℤ (@SemilatticeInf.toPartialOrder ℤ
      (@Lattice.toSemilatticeInf ℤ instLatticeInt))) := rfl

#synth Preorder ℤ

open Lean Elab Command in
/-- Records, at compile time, whether the two compiled values of `M` are the same term once the
namespace is renamed. The answer is expected to be `false`; the `rfl` above is what matters. -/
elab "#shim_term_report" : command => do
  let env ← getEnv
  let rename (e : Expr) : Expr := e.replace fun
    | .const n ls => if (`ShimErdos36).isPrefixOf n then
        some (.const (n.replacePrefix `ShimErdos36 `Erdos36) ls) else none
    | _ => none
  for c in [`Overlap, `MaxOverlap, `M, `MinOverlapQuotient] do
    let some a := env.find? (`ShimErdos36 ++ c) | throwError "missing shim constant {c}"
    let some b := env.find? (`Erdos36 ++ c) | throwError "missing upstream constant {c}"
    let some va := a.value? | throwError "no value"
    let some vb := b.value? | throwError "no value"
    logInfo m!"{c}: types are the same term: {rename a.type == b.type}; values are the same term: {rename va == vb}"

#shim_term_report

#print axioms overlap_eq
#print axioms maxOverlap_eq
#print axioms M_eq
#print axioms minOverlapQuotient_eq
#print axioms int_preorder_paths_agree
#print axioms int_preorder_consumer_path_agrees

end ShimDefEq
