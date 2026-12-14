import OnlineReachabilityPreservers.SharedBinsQuota

/-! Make the two selections independently, then keep incidences accepted at
both ends. Paths outside the prescribed support become empty. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {n p D L r q : ℕ}

abbrev marks (rows : Fin p → List (Fin n)) (i : Fin p) := (rows i).toFinset
abbrev hits (rows : Fin p → List (Fin n)) := occurrences (marks rows)
abbrev mass (rows : Fin p → List (Fin n)) := ∑ i, (rows i).length

theorem overlap (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (A : Fin n → Finset (Fin p)) (B : Fin p → Finset (Fin n))
    (left : ∀ v, A v ⊆ hits rows v) (right : ∀ i, B i ⊆ marks rows i) :
    ∃ cut, (∀ i, (cut i).Sublist (rows i)) ∧ (∀ v, hits cut v ⊆ A v) ∧
      (∀ i, marks cut i ⊆ B i) ∧
      (∑ v, (A v).card) + (∑ i, (B i).card) ≤ mass cut + mass rows := by
  let cut (i) := (rows i).filter fun v => decide (v ∈ occurrences A i ∩ B i)
  have part (i) : (cut i).Sublist (rows i) := List.filter_sublist
  have eq (i) : marks cut i = occurrences A i ∩ B i := by
    ext v
    simp only [marks,List.mem_toFinset,cut,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (right _ (mem_inter.mp m).2),m⟩⟩
  refine ⟨cut,part,?_,fun i => (eq i).le.trans (inter_subset_right ..),?_⟩
  · intro v i m
    have a := mem_occurrences.mp m
    rw [eq] at a
    exact mem_occurrences.mp (mem_inter.mp a).1
  rw [← sum_occurrences A,← sum_add_distrib,mass,mass,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have inc : occurrences A i ∪ B i ⊆ marks rows i := union_subset
    (fun v m => mem_occurrences.mp (left v (mem_occurrences.mp m))) (right i)
  rw [← List.toFinset_card_of_nodup ((part i).nodup (ss i)),← List.toFinset_card_of_nodup (ss i)]
  change _ ≤ (marks cut i).card + (marks rows i).card
  rw [eq]
  have le := card_le_card inc
  have := card_union_add_card_inter (occurrences A i) (B i)
  omega

theorem select (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (V : Finset (Fin n)) (I : Finset (Fin p))
    (pr : 0 < r) (pq : 0 < q) (bd : 30 ≤ D) (bl : 30 ≤ L)
    (pay : 16*mass rows ≤ 9*(score (hits rows) V (r*D) + score (marks rows) I (q*L))) :
    ∃ (cut : Fin p → List (Fin n)) (f : Fin p → Fin r) (g : Fin n → Fin q),
      (∀ i, (cut i).Sublist (rows i)) ∧ (∀ v, v ∉ V → hits cut v = ∅) ∧
      (∀ i, i ∉ I → marks cut i = ∅) ∧ (∀ v a, load (hits cut v) f a ≤ D) ∧
      (∀ i b, load (marks cut i) g b ≤ L) ∧ 3*mass rows ≤ 5*mass cut := by
  obtain ⟨f,A,left,off,top,paid⟩ := quota (hits rows) V pr bd
  obtain ⟨g,B,right,none,cap,cost⟩ := quota (marks rows) I pq bl
  obtain ⟨cut,part,sub,inside,low⟩ := overlap rows ss A B left right
  refine ⟨cut,f,g,part,fun v m => subset_empty.mp ((sub v).trans_eq (off v m)),
    fun i m => subset_empty.mp ((inside i).trans_eq (none i m)),?_,?_,by omega⟩
  · exact fun v a => (card_le_card (filter_subset_filter _ (sub v))).trans (top v a)
  exact fun i b => (card_le_card (filter_subset_filter _ (inside i))).trans (cap i b)

end OnlineReachabilityPreservers.SharedBins
