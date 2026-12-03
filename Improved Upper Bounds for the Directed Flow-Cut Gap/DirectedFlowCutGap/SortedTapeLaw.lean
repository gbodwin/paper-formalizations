import DirectedFlowCutGap.LocalSpanDraw

/-! Transfer the finite fair-tape sampler bound to any checked indexed
edge family whose draw uses the ordinary selected-slot routine. -/
namespace DirectedFlowCutGap.SortedTapeLaw

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open WeakDecomposition (familyLaw familyLaw_marginal)
open LabelledSurplusDraw (observedCut)

private theorem slot_count {A : Type} {N : Nat} (item : Fin N → A)
    (predicate : A → Prop) [DecidablePred predicate] :
    (List.ofFn item).countP (fun x => decide (predicate x)) =
      (Finset.univ.filter fun i => predicate (item i)).card := by
  let slots := List.finRange N
  have mapped : slots.map item = List.ofFn item := by
    change (List.ofFn fun i : Fin N => i).map item = List.ofFn item
    simp only [List.map_ofFn, Function.comp_def]
  have support : slots.toFinset = Finset.univ := by ext i; simp [slots]
  rw [← mapped, List.countP_map, ← support]
  exact (List.nodup_finRange N).card_eq_countP.symm

theorem fair {n : Nat} (positive : 0 < n) (item : Fin (2*n) → Finset (Edge n))
    (trials : Nat) (draw : Bits → Option (Draw n))
    (exactDraw : ∀ t, draw t = some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt item trials) t)) :
    let q := trials*FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map (fun tape => observedCut (draw tape))
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        ((familyLaw (by omega : 0 < 2*n) item).toOuterMeasure {X | e ∈ X}).toReal := by
  let L := List.ofFn item
  let q := trials*FairBitWords.width (2*n)
  let law := (EncodedSolverBits.fairTape q).map (fun tape => observedCut (draw tape))
  have len : L.length = 2*n := by simp [L]
  have nonempty : 0 < L.length := by rw [len]; omega
  have within : FiniteDrawTrees.Within q (BinaryFamilySampler.choose L trials) := by
    unfold q
    rw [← len]
    exact BinaryFamilySampler.choose_within L trials
  have drawn := congrArg (PMF.map (fun x : Option (Option (Finset (Edge n)) × Nat) =>
      (x.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape within (BinaryFamilySampler.choose_binary L trials))
  have lawEq : law = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    simpa [law, PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some,
      exactDraw, observedCut, BinaryFamilySampler.chooseAt_eq, L] using drawn
  change law none = _ ∧ ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  rw [lawEq]
  refine ⟨?_,?_⟩
  · exact (BinaryFamilySampler.choose_failure L nonempty trials).trans
      (congrArg (fun m => BoundedBitRejection.law m trials none) len)
  intro e
  rw [BinaryFamilySampler.choose_marginal L nonempty trials (fun X => e ∈ X)]
  have fraction : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  apply (mul_le_of_le_one_left fraction (sub_le_self _ ENNReal.toReal_nonneg)).trans
  rw [len]
  change ((List.ofFn item).countP (fun X => decide (e ∈ X)) : ℝ)/(2*n : Nat) ≤ _
  rw [slot_count, familyLaw_marginal]

end DirectedFlowCutGap.SortedTapeLaw
