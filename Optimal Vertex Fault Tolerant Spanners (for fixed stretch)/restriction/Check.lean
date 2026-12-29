import Restriction
import Lean.Util.CollectAxioms
open Finset SimpleGraph VFTSpanners FixedStretch FixedStretch.Restriction
attribute [local instance] Classical.propDecidable
namespace RerunCheck

/-- Supply the regular premise from the regular walk estimate alone. -/
theorem regularPremise (k : ℕ) (hk : 2 ≤ k) (m : Mode) :
    RegularCase m k 0 (walkConstant k) := by
  intro X _ _ J w f D r _ hf hw hd hn he hs hout
  have noLoop : ∀ e ∈ r, ¬ e.IsDiag := by
    intro e h
    apply J.not_isDiag_of_mem_edgeFinset
    rw [← he]
    exact List.mem_toFinset.mpr h
  have block : ∃ B : Finset (X × Sym2 X),
      IsBlockingSet (edgeGraph (chosen m w (2*k-1) f r)) (2*k-1+1) (B : Set (X × Sym2 X)) ∧
      B.card ≤ f*(chosen m w (2*k-1) f r).card := by
    cases m
    · exact greedy_blocking w _ f hw r hn hs noLoop
    · exact run_blocking w _ f hw r hn hs noLoop
  have und : edgeGraph J.edgeFinset = J := by
    ext u v
    simp [← mem_edgeSet,mem_edgeGraph,mem_edgeFinset]
    exact fun h => ((mem_edgeSet J).mp h).ne
  rw [hout,und,show 2*k-1+1 = 2*k by omega] at block
  obtain ⟨B,hB,hc⟩ := block
  exact regular_bound J k (Reg.ratio (2*k)) D f hk hf (by change 0 < Reg.ratio (2*k); unfold Reg.ratio; positivity)
    hB hc (fun x => (hd x).1) (fun x => (hd x).2)

/-- Expose both original list implementations on the induced vertex set. -/
theorem direct {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (s f : ℕ) (S : Finset V) :
    let i := Function.Embedding.subtype (fun x => x ∈ (↑S : Set V))
    let A := (greedyOutput G w s f).induce (↑S : Set V)
    let B := (output G w s f).induce (↑S : Set V)
    (∃ r, (List.map i.sym2Map r).Sublist (greedyInput G w) ∧
      r.Nodup ∧ r.toFinset = A.edgeFinset ∧
      r.Pairwise (fun e d => w (i.sym2Map d) ≤ w (i.sym2Map e)) ∧
      greedyEdges (w ∘ i.sym2Map) s f r = A.edgeFinset) ∧
    (∃ r, (List.map i.sym2Map r).Sublist (greedyInput G w) ∧
      r.Nodup ∧ r.toFinset = B.edgeFinset ∧
      r.Pairwise (fun e d => w (i.sym2Map d) ≤ w (i.sym2Map e)) ∧
      run (w ∘ i.sym2Map) s f r = B.edgeFinset) :=
  ⟨induced_rerun .vertex G w s f S,induced_rerun .edge G w s f S⟩

end RerunCheck
#print axioms RerunCheck.regularPremise
#print axioms RerunCheck.direct
#print axioms FixedStretch.Restriction.reduction

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut n : Nat := 0
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if mods[idx.toNat]? == some `Restriction then
        n := n+1
        for ax in ← collectAxioms name do
          unless permitted.contains ax do throwError "Unexpected axiom {ax} in {name}"
  unless n > 0 do throwError "No declarations audited"
  logInfo m!"Audited {n} declarations defined in Restriction."
  for root in #[``FixedStretch.Restriction.reduction, ``RerunCheck.regularPremise] do
    let mut todo := #[root]
    let mut visited : NameSet := {}
    for _ in [:2000000] do
      if todo.isEmpty then break
      let name := todo.back!
      todo := todo.pop
      if visited.contains name then continue
      visited := visited.insert name
      let some info := env.checked.get.find? name | throwError "Missing {name}"
      todo := todo ++ info.type.getUsedConstants
      match info with
      | .axiomInfo _ => unless permitted.contains name do throwError "Unexpected axiom {name}"
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | _ => pure ()
    unless todo.isEmpty do throwError "Incomplete check"
    for bad in #[``FixedStretch.theorem1,``FixedStretch.walk_upper,``FixedStretch.blocking_size] do
      if visited.contains bad then throwError "Circular dependency via {bad}"
    if root == ``FixedStretch.Restriction.reduction then
      unless visited.contains ``FixedStretch.Reg.lemma5 && visited.contains ``induced_rerun do
        throwError "Missing regularization or restriction dependency"
      if visited.contains ``regular_bound then throwError "Reduction should be conditional"
    else
      unless visited.contains ``regular_bound do throwError "Missing regular count"
    logInfo m!"Checked {visited.toArray.size} reachable constants for {root}. No general bound used."
