import Consumer.Original
import Consumer.Mutants
import Consumer.ShimDefEq

open Filter Set Lean Elab Command

example : atTop.limsup Erdos36.MinOverlapQuotient ≤
    (336183371864678965 : ℝ) / 882705526964617216 := Overlap.erdos36_upper

example : ∃ c : ℝ, IsGreatest {c : ℝ | Erdos36Consumer.Holds c} c ∧
    (1 : ℝ)/4 ≤ c ∧ c ≤ 336183371864678965 / 882705526964617216 :=
  Erdos36Consumer.optimal_constant_original

#print axioms Overlap.erdos36_upper
#print axioms Erdos36Consumer.optimal_constant_original
#print axioms Erdos36Consumer.upper_elementary

-- Upstream includes open entries. No accepted theorem may rely on those placeholders;
-- sharing a module with them is not a dependency on their proof terms.
run_cmd do
  let env ← getEnv
  let upstream := `FormalConjectures.ErdosProblems.«36»
  unless (env.getModuleIdx? `Overlap.FormalConjecturesDefs).isNone do
    throwError "the published shim is in scope, not a direct upstream test"
  let provider (n : Name) := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let defs := #[``Erdos36.Overlap, ``Erdos36.MaxOverlap, ``Erdos36.M, ``Erdos36.MinOverlapQuotient]
  for n in defs do
    unless provider n == some upstream do throwError "not the upstream definition: {n}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    let some m := provider n | continue
    if (`Consumer).isPrefixOf m && (ci matches .thmInfo _) then
      let ax ← collectAxioms n
      unless ax.all allowed.contains do throwError "unapproved axioms in {n}: {ax}"
      count := count + 1
  if count == 0 then throwError "no supplement theorem audited"
  logInfo m!"four actual upstream providers; checked axioms of {count} supplement theorems"
  let allowedUpstream := defs ++ #[`Erdos36.Overlap.eq_1, `Erdos36.Overlap.match_1]
  for root in #[``Overlap.erdos36_upper, ``Erdos36Consumer.optimal_constant_original] do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    let mut hit : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if provider n == some upstream then
        unless allowedUpstream.contains n do throwError "{root} used unexpected upstream result {n}"
        hit := hit.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          unless seen.contains d do todo := todo.push d
    unless defs.all hit.contains do throwError "not all four upstream definitions reached by {root}"
    logInfo m!"{root}: actual upstream proof dependencies {hit.toList.toArray.qsort Name.lt}"
  -- A deliberately unproved *upstream* comparator must be detected; never use it in a proof.
  let cmp := ``Erdos36.minimum_overlap.variants.upper.haugland_2022
  unless (← collectAxioms cmp).contains ``sorryAx do throwError "expected pinned negative control"
  logInfo "negative control: upstream placeholder detected"
