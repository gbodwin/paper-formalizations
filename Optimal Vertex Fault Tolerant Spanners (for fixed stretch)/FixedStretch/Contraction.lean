import FixedStretch.Transfer

namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {Y X I : Type} [DecidableEq Y] [DecidableEq X] [Fintype I]
variable (s : Stage Y X I)

omit [DecidableEq X] in
theorem load_bound (S : Finset Y) (L : ℕ)
    (h : ∀ y ∈ S, (univ.filter fun i => y ∈ s.cell i).card ≤ L) :
    ∑ i, (S ∩ s.cell i).card ≤ S.card * L := by
  have e (i : I) : S ∩ s.cell i = S.filter fun y => y ∈ s.cell i := by ext; simp
  simp_rw [e,card_filter]
  rw [sum_comm]
  apply le_trans (b := ∑ _y ∈ S, L)
  · apply sum_le_sum
    intro y hy
    simpa only [card_filter] using h y hy
  simp

omit [DecidableEq X] in
theorem loss {U : Finset Y} (hu : U ⊆ s.pool) {L A : ℕ}
    (hl : ∀ y ∈ s.pool, (univ.filter fun i => y ∈ s.cell i).card ≤ L)
    (hb : ∀ i, (s.pool ∩ s.cell i).card ≤ A*s.cap i) :
    s.pool.card ≤ (avail s U).card + (1+2*A*L)*U.card := by
  let bad := fun i => if s.cap i ≤ 2*(U ∩ s.cell i).card then s.pool ∩ s.cell i else ∅
  have sub : s.pool ⊆ avail s U ∪ (U ∪ univ.biUnion bad) := by
    intro y hy
    by_cases h : y ∈ U
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases hh : ∀ i, y ∈ s.cell i → 2*(U ∩ s.cell i).card < s.cap i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,hh⟩)
    push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,by unfold bad; rw [ite_eq_left he]; exact mem_inter.mpr ⟨hy,hi⟩⟩))
  have hi : (univ.biUnion bad).card ≤ 2*A*(U.card*L) := by
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_left (2*A) (load_bound s U L (fun y hy => hl y (hu hy))))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold bad
    split
    · rename_i h
      exact (hb i).trans ((Nat.mul_le_mul_left A h).trans_eq (by ring))
    simp
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans ((Nat.add_le_add_left hi _).trans_eq (by ring))) _))

omit [DecidableEq Y] [Fintype I] in
theorem distribution (a : Y → X) (P : Finset X) (T : Finset Y)
    (h : ∀ y ∈ T, a y ∈ P) :
    ∑ x ∈ P, (T.filter fun y => a y = x).card = T.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  exact (sum_congr (s₂ := T) (g := fun _ => 1) rfl
    (fun y hy => by simp [h y hy])).trans (by simp)

noncomputable def heavy (P : Finset X) (t : ℕ) (U : Finset Y) :=
  P.filter fun x => t ≤ (star s U x).card

theorem many (P : Finset X) (t D : ℕ) (U : Finset Y)
    (hp : ∀ y ∈ s.pool, s.role y ∈ P)
    (hd : ∀ x, (s.pool.filter fun y => s.role y = x).card ≤ D) :
    (avail s U).card ≤ (heavy s P t U).card * D + P.card*t := by
  have hsub : avail s U ⊆ s.pool := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  rw [← distribution s.role P (avail s U) (fun y hy => hp y (hsub hy))]
  change ∑ x ∈ P, (star s U x).card ≤ _
  rw [← sum_filter_add_sum_filter_not P (fun x => t ≤ (star s U x).card)]
  apply Nat.add_le_add
  · apply le_trans (b := ∑ _x ∈ heavy s P t U, D)
    · apply sum_le_sum
      intro x _
      exact (card_le_card (filter_subset_filter _ hsub)).trans (hd x)
    simp
  · refine (sum_le_sum (fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem transfer (P H : Finset X) (t D L A M : ℕ) (ht : 0 < t)
    (hp : ∀ y ∈ s.pool, s.role y ∈ P)
    (hd : ∀ x, (s.pool.filter fun y => s.role y = x).card ≤ D)
    (hl : ∀ y ∈ s.pool, (univ.filter fun i => y ∈ s.cell i).card ≤ L)
    (hb : ∀ i, (s.pool ∩ s.cell i).card ≤ A*s.cap i)
    (h : ∀ x i, 2*((s.pool.filter fun y => s.role y = x) ∩ s.cell i).card ≤ s.cap i)
    (total : ∃ i, s.pool ⊆ s.cell i ∧ s.cap i = M) :
    ∃ F ⊆ P, F ⊆ H ∧ t*F.card ≤ M ∧
      let U := run s P.toList ∅ F
      U ⊆ s.pool ∧ ok s U ∧ (∀ y ∈ U, s.role y ∈ F) ∧
      Disjoint (heavy s P t U) H ∧
      s.pool.card ≤ (heavy s P t U).card * D + P.card*t + (1+2*A*L)*U.card := by
  obtain ⟨F,hF,hpF,_,hu,ho,hc,hrole,hr⟩ :=
    scan s h H t ht P.toList P.nodup_toList ∅ (by simp [ok]) (empty_subset _)
  refine ⟨F,fun x hx => mem_toList.mp (hpF x hx),hF,?_,hu,ho,?_,?_,?_⟩
  · obtain ⟨i,hi,he⟩ := total
    have h' := ho i
    rw [inter_eq_left.mpr (hu.trans hi),he] at h'
    exact le_trans (by simpa using hc) h'
  · exact fun y hy => (hrole y hy).resolve_left (notMem_empty _)
  · intro S hS hH x hx
    obtain ⟨hx',hh⟩ := mem_filter.mp (hS hx)
    exact False.elim ((hr x (mem_toList.mpr hx') (hH hx)).not_ge hh)
  exact (loss s hu hl hb).trans (Nat.add_le_add_right (many s P t D _ hp hd) _)
end FixedStretch.Transfer
