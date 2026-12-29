import Directed.TieEpoch
namespace Directed.Direct
open Finset Witness Adaptive
variable {V : Type} {U : Finset V} {G : V → V → Prop} {m d : ℕ}

theorem lemma24 (u v x : V) (f : V → ℝ) : gain f u x ≤ gain f u v + gain f v x := by
  unfold gain
  apply max_le (add_nonneg (le_max_left ..) (le_max_left ..))
  linarith [le_max_right 0 (f v-f u),le_max_right 0 (f x-f v)]

theorem total24 (u v x : V) (f : Weights V) (P : Finset (Pair V)) :
    Q P f (u,x) ≤ Q P f (u,v) + Q P f (v,x) := by
  unfold Q
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => lemma24 u v x (f i)

/-- Matrix of reachable shortcuts on the indexed base path. Covers backward reachability too. -/
theorem lemma20 (path : Fin m → V) (hd : m ≤ 2^d)
    (order : ∀ i j, i ≤ j → Rel G U (path i) (path j)) :
    ∃ (S : Finset (Fin m × Fin m)) (M : Fin m → Finset (Fin m)),
      S.card ≤ 2*m*(d+1) ∧ (∀ i, (M i).card ≤ d+1) ∧
      (∀ e ∈ S, Rel G U (path e.1) (path e.2)) ∧
      ∀ i j, Rel G U (path i) (path j) → ∃ z ∈ M i, (i,z) ∈ S ∧ (z,j) ∈ S := by
  classical
  obtain ⟨M,h,q⟩ := centers hd
  let R := univ.biUnion (fun i => (M i).image (fun j => (i,j)))
  let S := (R ∪ R.image Prod.swap).filter (fun p => Rel G U (path p.1) (path p.2))
  have r : R.card ≤ m*(d+1) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (g:=fun _ => d+1) (fun i _ => card_image_le.trans (h i))).trans_eq (by simp)
  refine ⟨S,M,?_,h,fun _ k => (mem_filter.mp k).2,?_⟩
  · have t : (R.image Prod.swap).card ≤ m*(d+1) := card_image_le.trans r
    apply le_trans (card_filter_le ..)
    exact (card_union_le ..).trans ((Nat.add_le_add r t).trans_eq (by ring))
  intro i j edge
  have between : ∃ z ∈ M i, z ∈ M j ∧ Rel G U (path i) (path z) ∧ Rel G U (path z) (path j) := by
    rcases le_total i j with a|a
    · obtain ⟨z,hz,hy,l,u⟩ := q i j a
      exact ⟨z,hz,hy,order _ _ l,order _ _ u⟩
    obtain ⟨z,hz,hy,l,u⟩ := q j i a
    exact ⟨z,hy,hz,compose edge (order _ _ l),compose (order _ _ u) edge⟩
  obtain ⟨z,k,l,a,b⟩ := between
  have first (i) (u : z ∈ M i) : (i,z) ∈ R :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ u⟩
  exact ⟨z,k,mem_filter.mpr ⟨mem_union_left _ (first i k),a⟩,
    mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem Prod.swap (first j l)),b⟩⟩
end Directed.Direct
