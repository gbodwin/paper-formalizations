import DirectedFlowCutGap.CachedInventoryStates

/-! Exclude any candidate that has a strictly smaller admissible
candidate. Each original cut contains one retained candidate. -/
namespace DirectedFlowCutGap.MinimalInventoryCuts

def keep {E : Type} [DecidableEq E] (choices : List (Finset E)) : List (Finset E) :=
  choices.filter fun cut => choices.all fun other => !(decide (other ⊂ cut))

theorem mem_keep {E : Type} [DecidableEq E] (choices : List (Finset E)) (cut : Finset E) :
    cut ∈ keep choices ↔ cut ∈ choices ∧ ∀ smaller ∈ choices, ¬ smaller ⊂ cut := by
  simp only [keep,List.mem_filter,List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]

theorem keep_subset {E : Type} [DecidableEq E] (choices : List (Finset E)) : keep choices ⊆ choices :=
  fun _ member => ((mem_keep choices _).mp member).1

theorem keep_length_le {E : Type} [DecidableEq E] (choices : List (Finset E)) :
    (keep choices).length ≤ choices.length := List.length_filter_le _ _

theorem keeps_subset_of {E : Type} [DecidableEq E] (choices : List (Finset E)) {X : Finset E}
    (member : X ∈ choices) : ∃ Y ∈ keep choices, Y ⊆ X := by
  let allowed := choices.filter fun Y => decide (Y ⊆ X)
  have initial : X ∈ allowed := List.mem_filter.mpr ⟨member,decide_eq_true (Finset.Subset.refl _)⟩
  obtain ⟨Y,chosen⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := Finset.card) initial)
  have ⟨listed,within⟩ := List.mem_filter.mp (List.minOn?_mem chosen)
  have minimal (Z : Finset E) (part : Z ∈ allowed) : Y.card ≤ Z.card := by
    rw [← List.minOn_eq_of_minOn?_eq_some chosen]
    exact List.apply_minOn_le_of_mem part
  refine ⟨Y,(mem_keep choices Y).mpr ⟨listed,?_⟩,of_decide_eq_true within⟩
  intro Z chosenZ strictlySmaller
  have contains := (Finset.ssubset_iff_subset_ne.mp strictlySmaller).1.trans (of_decide_eq_true within)
  have inList : Z ∈ allowed := List.mem_filter.mpr ⟨chosenZ,decide_eq_true contains⟩
  exact (not_lt_of_ge (minimal Z inList)) (Finset.card_lt_card strictlySmaller)

theorem family_exists {E : Type} [DecidableEq E] (choices : List (Finset E)) (L : List (Finset E))
    (admitted : ∀ X ∈ L, X ∈ choices) :
    ∃ R : List (Finset E), R.length = L.length ∧ (∀ Y ∈ R, Y ∈ keep choices) ∧
      ∀ e, R.countP (fun Y => decide (e ∈ Y)) ≤ L.countP (fun X => decide (e ∈ X)) := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,fun _ => le_rfl⟩
  | cons cut rest ih =>
    obtain ⟨first,kept,subset⟩ := keeps_subset_of choices (admitted cut List.mem_cons_self)
    obtain ⟨R,length,valid,counts⟩ := ih fun X member => admitted X (List.mem_cons_of_mem _ member)
    refine ⟨first::R,by simp [length],?_ ,?_⟩
    · intro Y member
      exact (List.mem_cons.mp member).elim (fun same => same.symm ▸ kept) (valid Y)
    · intro e
      have prior := counts e
      by_cases selected : e ∈ first
      · have included := subset selected
        simp only [List.countP_cons,decide_eq_true selected,decide_eq_true included,ite_true]
        omega
      · simp only [List.countP_cons,decide_eq_false selected,Bool.false_eq_true,ite_false]
        by_cases inCut : e ∈ cut <;> simp [inCut] <;> omega

theorem rational_loss_le_of_counts {n : Nat}
    (A : BinaryFractionalWalkOracle.Adjacency n) (w : RationalEdgeThresholds.Weights n)
    {L R : List (Finset (RationalExactEdgeOracle.Edge n))} (length : L.length = R.length)
    (leCount : ∀ e, L.countP (fun X => decide (e ∈ X)) ≤ R.countP (fun X => decide (e ∈ X))) :
    RationalShortUniformSearch.loss A w L ≤ RationalShortUniformSearch.loss A w R := by
  unfold RationalShortUniformSearch.loss
  apply Finset.sup_le
  intro e member
  let paid := RationalEdgeDecomposition.originalWeight A w e
  have ratio : (L.countP (fun X => decide (e ∈ X)) : NNRat) / (L.length : NNRat) ≤
      (R.countP (fun X => decide (e ∈ X)) : NNRat) / (R.length : NNRat) := by
    rw [length]
    exact div_le_div_of_nonneg_right (by exact_mod_cast leCount e) (by positivity)
  have score := div_le_div_of_nonneg_right ratio (by positivity : 0 ≤ paid)
  have claim := Finset.le_sup
      (f := fun e => ((R.countP (fun X => decide (e ∈ X)) : NNRat)/(R.length : NNRat)) /
        RationalEdgeDecomposition.originalWeight A w e) member
  exact score.trans claim

end DirectedFlowCutGap.MinimalInventoryCuts
