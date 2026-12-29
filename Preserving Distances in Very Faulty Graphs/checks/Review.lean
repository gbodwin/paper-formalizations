import Auxiliary
import Lean.Util.CollectAxioms
/-! Separate type checks for the author review. This file is outside
the two proof libraries and does not alter their declarations. -/
set_option exponentiation.threshold 50000
namespace Review
open VeryFaulty VeryFaulty.Unit VeryFaulty.Unit.Appendix

theorem viaB3 (p : ℕ) (hp : 0 < p) :
    ∃ N, ∀ n ≥ N, ∃ A : Block, Fintype.card A.V = n ∧
      Lower A 2 0 (11*p-1) (10*p) (2*factor 4*factor 4) := by
  obtain ⟨t,input⟩ := supply34 p hp
  exact ⟨_,family34 hp input⟩

theorem viaB6 :
    ∃ N, ∀ n ≥ N, ∃ (A : Block) (β : ℕ), Fintype.card A.V = n ∧
      n ≤ 2*factor 4*β^30735 ∧ Lower A 2 β 20001 20000 (2*factor 4*factor 4) := by
  obtain ⟨t,input⟩ := supply35
  exact ⟨_,family35 (by decide) (by decide) input⟩

open VeryFaulty.Weighted.Directed Finset
/-- v1 lines 1014–1017 benchmark exactly n ordered demands. -/
theorem exactCount (n m : ℕ) : Budget n m ↔
    ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ (G : Arcs V) (w : V × V → ℝ),
      (∀ i ∈ G, 0 ≤ w i) → ∀ P : Arcs V, P.card = n →
      ∃ H, DPsub G H w P ∧ H.card ≤ m := by
  constructor
  · intro h V inst v G w hw P eq
    exact h V v G w hw P eq.le
  intro h V inst v G w hw P le
  have enough : n ≤ (univ : Arcs V).card := by
    rw [card_univ,Fintype.card_prod,v]
    nlinarith
  obtain ⟨Q,pq,_,q⟩ := exists_subsuperset_card_eq (subset_univ P) le enough
  obtain ⟨H,ok,b⟩ := h V v G w hw Q q
  exact ⟨H,⟨ok.1,fun _ _ e => ok.2 (pq e)⟩,b⟩
end Review
#print axioms Review.viaB3
#print axioms Review.viaB6
#print axioms Review.exactCount

/- Traverse kernel declaration types and proof bodies within the project.
The aggregate Audit.lean independently checks imported axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let internal := fun n => match env.getModuleIdxFor? n with
    | some i => let m := mods[i.toNat]!
                (`VeryFaulty).isPrefixOf m || (`Auxiliary).isPrefixOf m
    | none => (`Review).isPrefixOf n
  let probes : Array (Name × Array Name) := #[
    (`VeryFaulty.Unit.theorem34, #[`VeryFaulty.Unit.Tangent.inner]),
    (`VeryFaulty.Unit.theorem35, #[`VeryFaulty.Unit.Tracks.rich]),
    (`VeryFaulty.Unit.OracleFamily.theorem36, #[`VeryFaulty.Unit.Tracks.code]),
    (`VeryFaulty.Unit.Appendix.lemmaB3, #[`VeryFaulty.Unit.Appendix.Core.prune]),
    (`VeryFaulty.Unit.Appendix.lemmaB6, #[`VeryFaulty.Unit.Appendix.Core.gap]),
    (`Review.viaB3, #[`VeryFaulty.Unit.family34,`VeryFaulty.Unit.Appendix.lemmaB3]),
    (`Review.viaB6, #[`VeryFaulty.Unit.family35,`VeryFaulty.Unit.Appendix.Additive.build]),
    (`Review.exactCount, #[]),
    (`VeryFaulty.Source.full21, #[]),
    (`VeryFaulty.Source.full28, #[]),
    (`VeryFaulty.Unit.theorem31, #[]),
    (`VeryFaulty.Unit.theoremB9, #[]),
    (`VeryFaulty.Weighted.theorem41, #[]),
    (`VeryFaulty.theorem43, #[]),
    (`VeryFaulty.theorem44_edges, #[]),
    (`VeryFaulty.theorem44_bits, #[]),
    (`VeryFaulty.Weighted.Directed.upper, #[]),
    (`VeryFaulty.Weighted.Directed.directed_lower, #[])]
  for (root, required) in probes do
    let mut seen : NameSet := {}
    let mut todo := [root]
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n || !internal n then continue
      seen := seen.insert n
      count := count+1
      let some info := env.checked.get.find? n | throwError "Unknown kernel entry {n}"
      for f in info.type.getUsedConstants do todo := f :: todo
      let body := match info with
        | .defnInfo d => d.value.getUsedConstants
        | .thmInfo t => t.value.getUsedConstants
        | .opaqueInfo o => o.value.getUsedConstants
        | .inductInfo i => i.ctors.toArray
        | _ => #[]
      for f in body do todo := f :: todo
      if (`VeryFaulty.Diagnostics).isPrefixOf n || (`VeryFaulty.Unit.Subdivision).isPrefixOf n ||
          n == `VeryFaulty.Unit.selection36 then
        throwError "Unexpected dependency of {root} on {n}"
      if #[`VeryFaulty.Unit.theorem34,`VeryFaulty.Unit.theorem35,
          `VeryFaulty.Unit.OracleFamily.theorem36].contains root &&
          (`VeryFaulty.Unit.Appendix).isPrefixOf n then
        throwError "Unexpected auxiliary dependency {n}"
    for n in required do
      unless seen.contains n do throwError "Missing dependency of {root} on {n}"
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "Unexpected dependency in {root}"
    logInfo m!"{root} visits {count} project declarations, required {required}, axioms {axioms}"
