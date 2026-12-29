import Directed.Weighted
import Mathlib.Data.Finset.Max

/-! Finite Fourier–Motzkin elimination over a linearly ordered field.
No separation theorem or optimization oracle. -/
namespace Directed
open Finset
variable {I J K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem interval (T : Finset I) (a d : I → K)
    (hu : ∀ i ∈ T, 0 ≤ a i → 0 ≤ d i)
    (hm : ∀ p ∈ T, ∀ q ∈ T, 0 < a p → a q < 0 → 0 ≤ (-a q) * d p + a p * d q) :
    ∃ x : K, 0 ≤ x ∧ ∀ i ∈ T, a i * x ≤ d i := by
  classical
  let L := insert (0 : K) ((T.filter (fun i => a i < 0)).image (fun i => d i / a i))
  have h0 : (0 : K) ∈ L := mem_insert_self _ _
  let x := L.max' ⟨0,h0⟩
  have hx : 0 ≤ x := le_max' L 0 h0
  refine ⟨x, hx, ?_⟩
  intro i hi
  rcases lt_trichotomy (a i) 0 with hn | hz | hp
  · have he : d i / a i ∈ L :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi, hn⟩))
    rw [mul_comm]
    exact (div_le_iff_of_neg hn).mp (le_max' L _ he)
  · rw [hz, zero_mul]
    exact hu i hi hz.ge
  · have he : x ∈ L := max'_mem _ _
    rcases mem_insert.mp he with h | h
    · rw [h, mul_zero]
      exact hu i hi hp.le
    obtain ⟨q, hq, eq⟩ := mem_image.mp h
    obtain ⟨hq', hn⟩ := mem_filter.mp hq
    rw [← eq, ← mul_div_assoc, div_le_iff_of_neg hn]
    linarith [hm i hi q hq' hp hn]

/-- If every valid inequality with nonnegative coefficients has nonnegative
right side, all finite families of valid inequalities have a common
nonnegative solution. Validity must be closed under nonnegative combinations. -/
theorem eliminate [Nonempty I] (a : I → J → K) (b : I → K) (S : Finset J)
    (P : I → Prop)
    (mix : ∀ p q, P p → P q → ∀ u v : K, 0 ≤ u → 0 ≤ v →
      ∃ r, P r ∧ b r = u * b p + v * b q ∧ ∀ j, a r j = u * a p j + v * a q j)
    (good : ∀ p, P p → (∀ j ∈ S, 0 ≤ a p j) → 0 ≤ b p)
    (T : Finset I) (ht : ∀ p ∈ T, P p) :
    ∃ x : J → K, (∀ j, 0 ≤ x j) ∧ ∀ p ∈ T, ∑ j ∈ S, a p j * x j ≤ b p := by
  classical
  induction S using Finset.induction_on generalizing T P with
  | empty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun p hp => by
      rw [sum_empty]
      exact good p (ht p hp) (by simp)⟩
  | @insert j S hj ih =>
    let Q (p : I) := P p ∧ 0 ≤ a p j
    let pairs := (T ×ˢ T).filter (fun e => 0 < a e.1 j ∧ a e.2 j < 0)
    have aux : ∀ e ∈ pairs, ∃ r, Q r ∧ b r = -a e.2 j * b e.1 + a e.1 j * b e.2 ∧
        ∀ k, a r k = -a e.2 j * a e.1 k + a e.1 j * a e.2 k := by
      intro e he
      obtain ⟨hm,hp,hn⟩ := mem_filter.mp he
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      obtain ⟨r,hr,hb,ha⟩ := mix _ _ (ht _ h1) (ht _ h2) _ _ (neg_nonneg.mpr hn.le) hp.le
      exact ⟨r, ⟨hr, by rw [ha]; exact le_of_eq (by ring)⟩, hb, ha⟩
    choose! combine hc using aux
    let T' := (T.filter (fun p => 0 ≤ a p j)) ∪ pairs.image combine
    have ht' : ∀ p ∈ T', Q p := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ⟨ht p (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      obtain ⟨e, he, rfl⟩ := mem_image.mp h
      exact (hc e he).1
    have mq : ∀ p q, Q p → Q q → ∀ u v : K, 0 ≤ u → 0 ≤ v →
        ∃ r, Q r ∧ b r = u * b p + v * b q ∧ ∀ k, a r k = u * a p k + v * a q k := by
      intro p q hp hq u v hu hv
      obtain ⟨r,hr,hb,ha⟩ := mix _ _ hp.1 hq.1 _ _ hu hv
      exact ⟨r, ⟨hr, by rw [ha]; exact add_nonneg (mul_nonneg hu hp.2) (mul_nonneg hv hq.2)⟩,
        hb, ha⟩
    have gq : ∀ p, Q p → (∀ k ∈ S, 0 ≤ a p k) → 0 ≤ b p := by
      intro p hp hk
      apply good p hp.1
      intro k h
      rcases mem_insert.mp h with rfl | h
      · exact hp.2
      · exact hk k h
    obtain ⟨x, hx, hT⟩ := ih Q mq gq T' ht'
    let d (p : I) := b p - ∑ k ∈ S, a p k * x k
    have hu : ∀ p ∈ T, 0 ≤ a p j → 0 ≤ d p := fun p hp he =>
      sub_nonneg.mpr (hT p (mem_union_left _ (mem_filter.mpr ⟨hp, he⟩)))
    have hm : ∀ p ∈ T, ∀ q ∈ T, 0 < a p j → a q j < 0 →
        0 ≤ -a q j * d p + a p j * d q := by
      intro p hp q hq hpos hneg
      have he : (p,q) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hpos,hneg⟩
      have h := hT _ (mem_union_right _ (mem_image_of_mem combine he))
      obtain ⟨_,hb,ha⟩ := hc _ he
      simp only [hb,ha,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at h
      unfold d
      linarith
    obtain ⟨t,ht0,hbound⟩ := interval T (fun p => a p j) d hu hm
    refine ⟨Function.update x j t, fun k => ?_, ?_⟩
    · by_cases h : k = j
      · subst k
        simpa using ht0
      · simpa [h] using hx k
    · intro p hp
      rw [sum_insert hj, Function.update_self]
      have h : ∑ k ∈ S, a p k * Function.update x j t k = ∑ k ∈ S, a p k * x k := by
        apply sum_congr rfl
        intro k hk
        rw [Function.update_of_ne (show k ≠ j by rintro rfl; contradiction)]
      rw [h]
      exact le_sub_iff_add_le.mp (hbound p hp)
end Directed
