import OnlineReachabilityPreservers.HalfBridgeReversalGraphs

/-! Three rows force many deletions before reversals can cross two classes. -/

namespace OnlineReachabilityPreservers

open Finset

/-- The three edges of a row triangle each give a block of vertices. -/
abbrev TriangleBlockVertex (copies : ℕ) := RowReversalVertex (⊤ : SimpleGraph (Fin 3)) copies

/-- Each pair of rows lists its shared block in opposite orders. -/
noncomputable def triangleBlockRows (copies : ℕ) : Fin 3 → List (TriangleBlockVertex copies) :=
  rowReversalPaths (⊤ : SimpleGraph (Fin 3)) copies

theorem triangleBlockRows_simple (copies : ℕ) (i : Fin 3) : (triangleBlockRows copies i).Nodup :=
  rowReversalPaths_simple _ copies i

theorem triangleBlockRows_halfFree (copies cutoff : ℕ) :
    HalfBridgeFree (SourceAudit.BeforeIn (triangleBlockRows copies)) cutoff :=
  rowReversalPaths_halfFree _ copies cutoff

private theorem triangleBlockGroup_card :
    Nat.card (RowReversalGroup (⊤ : SimpleGraph (Fin 3)))=3 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem triangleBlockVertex_card (copies : ℕ) : Nat.card (TriangleBlockVertex copies)=3*copies := by
  rw [Nat.card_congr (ofLex : TriangleBlockVertex copies ≃
    RowReversalGroup (⊤ : SimpleGraph (Fin 3)) × Fin copies),Nat.card_prod,triangleBlockGroup_card,Nat.card_fin]

/-- The triangle has exactly six incidences per copy index. -/
theorem triangleBlockRows_total_length (copies : ℕ) :
    (∑ i, (triangleBlockRows copies i).length)=6*copies := by
  rw [triangleBlockRows,rowReversalPaths_total_length,show Nat.card (TriangleBlockVertex copies)=3*copies
    from triangleBlockVertex_card copies]
  omega

private theorem triangle_same_class (classes : Fin 3 → Bool) : ∃ a b, a<b ∧ classes a=classes b := by
  have finite : ∀ label : Fin 3 → Bool, ∃ a b, a<b ∧ label a=label b := by decide
  exact finite classes

/-- A two-class repair must erase at least one block's size minus one. -/
theorem triangleBlockRows_two_class_loss (copies : ℕ) (kept : Fin 3 → List (TriangleBlockVertex copies))
    (sub : ∀ i, (kept i).Sublist (triangleBlockRows copies i)) (classes : Fin 3 → Bool)
    (separate : ∀ {i j x y}, i≠j → SourceAudit.BeforeIn kept i x y → SourceAudit.BeforeIn kept j y x →
      classes i≠classes j) :
    (∑ i, (kept i).length)+copies≤6*copies+1 := by
  obtain ⟨a,b,ordered,same⟩ := triangle_same_class classes
  have edge : (⊤ : SimpleGraph (Fin 3)).Adj a b := by simpa using ordered.ne
  have pair := rowReversalPaths_same_class_loss ordered edge kept sub classes same (fun {_ _ _ _} => separate)
  change (kept a).length+(kept b).length+copies≤
    (triangleBlockRows copies a).length+(triangleBlockRows copies b).length+1 at pair
  let loss (i : Fin 3) := (triangleBlockRows copies i).length-(kept i).length
  have total : (∑ i, (kept i).length)+(∑ i, loss i)=6*copies := by
    rw [← sum_add_distrib,← triangleBlockRows_total_length]
    exact sum_congr rfl fun i _ => Nat.add_sub_of_le (sub i).length_le
  have lossA : (kept a).length+loss a=(triangleBlockRows copies a).length :=
    Nat.add_sub_of_le (sub a).length_le
  have lossB : (kept b).length+loss b=(triangleBlockRows copies b).length :=
    Nat.add_sub_of_le (sub b).length_le
  have atLeast : loss a+loss b≤∑ i, loss i := by
    have count := sum_le_sum_of_subset (subset_univ ({a,b} : Finset (Fin 3))) (f := loss)
    rwa [sum_pair ordered.ne] at count
  omega

end OnlineReachabilityPreservers
