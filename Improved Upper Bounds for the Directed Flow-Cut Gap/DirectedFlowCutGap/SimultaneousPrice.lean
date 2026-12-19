import DirectedFlowCutGap.CompactPaidFrame

/-! Every bad event is an upper interval in the price of the same output.
Even for an infinite family of comparators, the union is attained by one
of them when it is nonempty, since the output type is finite. -/
namespace DirectedFlowCutGap.SimultaneousPrice
open FiniteAmplification
open scoped NNReal

theorem uniform {A W : Type} [Finite A] (law : PMF (Option A)) (price : A → ℝ)
    (feasible : W → Prop) (threshold bound : W → ℝ)
    (raised : ∀ w, threshold w ≤ bound w) {δ : ℝ} (nonneg : 0 ≤ δ)
    (single : ∀ w, feasible w →
      probability law (fun out => out.elim False (fun a => threshold w < price a)) ≤ δ) :
    probability law (fun out => out.elim False (fun a =>
      ∃ w, feasible w ∧ bound w < price a)) ≤ δ := by
  classical
  let := Fintype.ofFinite A
  let bad (a : A) := ∃ w, feasible w ∧ bound w < price a
  let failures := Finset.univ.filter bad
  by_cases has : failures.Nonempty
  · obtain ⟨a,mem,least⟩ := Finset.exists_min_image failures price has
    obtain ⟨w,ok,expensive⟩ := (Finset.mem_filter.mp mem).2
    refine le_trans ?_ (single w ok)
    unfold probability
    have finite (Q : Set (Option A)) : law.toOuterMeasure Q ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]
      exact law.tsum_coe_indicator_ne_top Q
    apply ENNReal.toReal_mono (finite _) (law.toOuterMeasure.mono ?_)
    · intro out h
      cases out with
      | none => exact h
      | some b =>
        have hit : b ∈ failures := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        exact (raised w).trans_lt (expensive.trans_le (least b hit))
  · have empty : {out : Option A | out.elim False (fun a =>
        ∃ w, feasible w ∧ bound w < price a)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro out h
      cases out with
      | none => exact h
      | some b => exact has ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    unfold probability
    rw [empty]
    simpa using nonneg

theorem finiteV (n : ℕ) : Finite (EncodedVertexSolver.Output n) := by
  let make : Option (FractionalCoverRawGraph.Pair n ⊕ (Fin n → Bool)) →
      EncodedVertexSolver.Output n
    | none => .invalid
    | some (.inl x) => .infeasible x
    | some (.inr x) => .cut (Vector.ofFn x)
  apply Finite.of_surjective make
  intro out
  cases out with
  | invalid => exact ⟨none,rfl⟩
  | infeasible x => exact ⟨some (.inl x),rfl⟩
  | cut mask =>
    refine ⟨some (.inr (fun i => mask[i.val])),?_⟩
    simp only [make]
    congr 1
    ext i h
    simp

theorem finiteE (n : ℕ) : Finite (EncodedEdgeSolver.Output n) := by
  let make : Option (Option (EncodedEdgeGadget.Pair n) ⊕ (Fin n → Fin n → Bool)) →
      EncodedEdgeSolver.Output n
    | none => .invalid
    | some (.inl x) => .infeasible x
    | some (.inr x) => .cut (Vector.ofFn fun i => Vector.ofFn (x i))
  apply Finite.of_surjective make
  intro out
  cases out with
  | invalid => exact ⟨none,rfl⟩
  | infeasible x => exact ⟨some (.inl x),rfl⟩
  | cut mask =>
    refine ⟨some (.inr (fun i j => mask[i.val][j.val])),?_⟩
    simp only [make]
    congr 1
    ext i h j k
    simp

end DirectedFlowCutGap.SimultaneousPrice
