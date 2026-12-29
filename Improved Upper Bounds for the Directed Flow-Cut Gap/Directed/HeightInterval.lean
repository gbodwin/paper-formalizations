import Directed.HeightRat
namespace Directed.Height
open Finset

theorem interval {I : Type} (T : Finset I) (a d : I → ℚ)
    (hu : ∀ i ∈ T, 0 ≤ a i → 0 ≤ d i)
    (hm : ∀ p ∈ T, ∀ q ∈ T, 0 < a p → a q < 0 → 0 ≤ (-a q) * d p + a p * d q)
    {u v : ℕ} (ha : ∀ i ∈ T, Small u (a i)) (hd : ∀ i ∈ T, Small v (d i)) :
    ∃ x : ℚ, Small (v+u) x ∧ 0 ≤ x ∧ ∀ i ∈ T, a i * x ≤ d i := by
  classical
  let L := insert (0 : ℚ) ((T.filter (fun i => a i < 0)).image (fun i => d i / a i))
  have h0 : (0 : ℚ) ∈ L := mem_insert_self _ _
  let x := L.max' ⟨0,h0⟩
  have hx : 0 ≤ x := le_max' L 0 h0
  refine ⟨x, ?_, hx, ?_⟩
  · have he : x ∈ L := max'_mem _ _
    rcases mem_insert.mp he with h | h
    · rw [h]; exact zero _
    obtain ⟨q,hq,eq⟩ := mem_image.mp h
    have h := (mem_filter.mp hq).1
    rw [← eq]
    exact (hd q h).div (ha q h)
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

end Directed.Height
