import Spanning.DriftPot

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ} (G H : Graph (Vertex n))

noncomputable def bad (v : Vertex n) := (nb G v).filter fun w =>
  (nb G v).card ≤ (nb G w).card ∧ ¬Reach H v w

theorem cover (simple : Simple G) :
    (crossing G H).card ≤ ∑ v, (bad G H v).card := by
  let B v := (bad G H v).image (key v)
  have sub : crossing G H ⊆ univ.biUnion B := by
    intro e he
    obtain ⟨m,q⟩ := mem_filter.mp he
    rcases le_total (nb G e.1).card (nb G e.2).card with a|a
    · exact mem_biUnion.mpr ⟨e.1,mem_univ _,mem_image.mpr ⟨e.2,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl m⟩,a,q⟩,canonical simple m⟩⟩
    · exact mem_biUnion.mpr ⟨e.2,mem_univ _,mem_image.mpr ⟨e.1,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr m⟩,a,fun p => q p.symm⟩,
          (key_swap ..).trans (canonical simple m)⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem fiber_sum (X : Graph (Vertex n)) (g : Vertex n × Vertex n → Vertex n) :
    ∑ v, (X.filter fun e => g e = v).card = X.card := by
  simpa using sum_fiberwise_of_maps_to (s := X) (t := univ) (g := g)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))

theorem cap : pot G H ≤ n + 2*(crossing G H).card := by
  let S := reps G H
  let X := crossing G H
  let Y v := univ.filter fun w => Reach H v w
  let R (v : Vertex n) := (X.filter fun e => e.1 = v).image Prod.snd
  let L (v : Vertex n) := (X.filter fun e => e.2 = v).image Prod.fst
  have dis : (↑S : Set (Vertex n)).PairwiseDisjoint Y := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro w a b
    exact ne ((optimal_spec G H).1 u hu v hv
      ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm))
  have b : (∑ v ∈ S, (Y v).card) ≤ n := by
    rw [← card_biUnion dis]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have c (v : Vertex n) : (nb G v).card ≤ (Y v).card +
      ((X.filter fun e => e.1 = v).card + (X.filter fun e => e.2 = v).card) := by
    have sub : nb G v ⊆ Y v ∪ (R v ∪ L v) := by
      intro w hw
      by_cases q : Reach H v w
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,q⟩)
      apply mem_union_right
      rcases (mem_filter.mp hw).2 with h|h
      · exact mem_union_left _ (mem_image.mpr ⟨(v,w),mem_filter.mpr
          ⟨mem_filter.mpr ⟨h,q⟩,rfl⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(w,v),mem_filter.mpr
          ⟨mem_filter.mpr ⟨h,fun z => q z.symm⟩,rfl⟩,rfl⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))))
  apply le_trans (sum_le_sum (s := S) fun i _ => c i)
  rw [sum_add_distrib]
  apply Nat.add_le_add b
  apply (sum_le_sum_of_subset (subset_univ S)).trans
  rw [sum_add_distrib,fiber_sum X Prod.fst,fiber_sum X Prod.snd,two_mul]

end Spanning.Out.Drift
