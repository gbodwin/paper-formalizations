import OnlineReachabilityPreservers.SeparatorDeficit

/-! Cut the bipartite incidence graph into two sides. Count edges with
endpoints on different sides, using every vertex and every row as a slot. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B : ℕ} {rows : Family n p}

noncomputable def inside (rows : Family n p) (X : Finset (Fin n)) (I : Finset (Fin p)) :=
  (pieceIncidences rows univ).filter fun e => e.2 ∈ X ∧ e.1 ∈ I

noncomputable def crossing (rows : Family n p) (X : Finset (Fin n)) (I : Finset (Fin p)) :=
  (pieceIncidences rows univ).filter fun e => ¬ (e.2 ∈ X ↔ e.1 ∈ I)

theorem capacity (rows : Family n p) (X : Finset (Fin n)) (I : Finset (Fin p)) :
    (inside rows X I).image Prod.snd ⊆ X ∧ (inside rows X I).image Prod.fst ⊆ I := by
  constructor
  · intro x on
    obtain ⟨e,hit,rfl⟩ := mem_image.mp on
    exact (mem_filter.mp hit).2.1
  intro i on
  obtain ⟨e,hit,rfl⟩ := mem_image.mp on
  exact (mem_filter.mp hit).2.2

theorem count (ss : ∀ i, (rows i).Nodup) (X : Finset (Fin n)) (I : Finset (Fin p)) :
    (inside rows X I).card + (inside rows Xᶜ Iᶜ).card + (crossing rows X I).card = mass rows := by
  have diff : Disjoint (inside rows X I) (inside rows Xᶜ Iᶜ) := by
    apply disjoint_left.mpr
    intro e l r
    exact (mem_compl.mp (mem_filter.mp r).2.1) (mem_filter.mp l).2.1
  have parts : inside rows X I ∪ inside rows Xᶜ Iᶜ =
      (pieceIncidences rows univ).filter (fun e => e.2 ∈ X ↔ e.1 ∈ I) := by
    ext e
    simp only [inside,mem_union,mem_filter,mem_compl]
    tauto
  rw [← card_union_of_disjoint diff,parts,crossing,card_filter_add_card_filter_not]
  exact pieceIncidences_card ss univ

/-- Uniform bound on the number of crossing incidences for every nontrivial cut.
The two minima need not be attained on the same side. -/
def ExpansionAt (C : ℕ) (rows : Family n p) : Prop :=
  ∀ (X : Finset (Fin n)) (I : Finset (Fin p)), 0 < X.card + I.card → X.card + I.card < n+p →
    gain (min (inside rows X I).card (inside rows Xᶜ Iᶜ).card) +
      2*(C : ℚ)*gain (min (X.card + I.card) (Xᶜ.card + Iᶜ.card)) <
    2*((crossing rows X I).card : ℚ)

theorem Minimum.cut (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k) : ExpansionAt C rows := by
  intro X I left right
  obtain ⟨xs,is⟩ := capacity rows X I
  obtain ⟨xc,ic⟩ := capacity rows Xᶜ Iᶜ
  have xv : X.card + Xᶜ.card = n := by simp
  have ip : I.card + Iᶜ.card = p := by simp
  obtain ⟨_,price⟩ := h.separate ss legal (filter_subset _ _) (filter_subset _ _)
    (card_le_card xs) (card_le_card is) (card_le_card xc) (card_le_card ic) xv ip left (by omega)
  rw [← count ss X I,Nat.cast_add,Nat.cast_add] at price
  simp only [inside] at price ⊢
  linarith

end OnlineReachabilityPreservers.Comparison.Separator
