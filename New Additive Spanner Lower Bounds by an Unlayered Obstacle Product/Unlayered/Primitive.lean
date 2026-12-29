import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Unlayered.Spanners
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-! Elementary counting of primitive lattice steps with large second coordinate. -/
namespace Unlayered.Chain
open Finset

def box (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def scaled (n d : ℕ) := (box (n/d)).image (fun p => (p.1*d,p.2*d))
def good (n : ℕ) (p : ℕ × ℕ) := p.1.Coprime p.2 ∧ n ≤ 8*p.2

open scoped Classical in
noncomputable def steps (n : ℕ) := (box n).filter (good n)

theorem card_box (n : ℕ) : (box n).card = n^2 := by
  simp [box,card_product,Nat.card_Icc,sq]

theorem scaled_le (n d : ℕ) : (scaled n d).card ≤ (n/d)^2 :=
  (card_image_le).trans (card_box _).le

theorem scale_mem {n d : ℕ} {p : ℕ × ℕ} (h : p ∈ box n)
    (hd : 0 < d) (h₁ : d ∣ p.1) (h₂ : d ∣ p.2) : p ∈ scaled n d := by
  obtain ⟨⟨hp,hp'⟩,⟨hq,hq'⟩⟩ : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) := by
    simpa only [box,mem_product,mem_Icc] using h
  refine mem_image.mpr ⟨(p.1/d,p.2/d),?_,Prod.ext (Nat.div_mul_cancel h₁) (Nat.div_mul_cancel h₂)⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp h₁) hd,
    Nat.div_le_div_right hp'⟩,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq h₂) hd,
    Nat.div_le_div_right hq'⟩⟩

theorem reciprocal (n i : ℕ) :
    (n/(i+3))^2 + n^2/(i+3) ≤ n^2/(i+2) := by
  let a := n/(i+3)
  let b := n^2/(i+3)
  have ha : a^2*(i+3)^2 ≤ n^2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) 2
  have hb : b*(i+3) ≤ n^2 := Nat.div_mul_le_self ..
  apply (Nat.le_div_iff_mul_le (by omega : 0 < i+2)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < i+3)
  change (a^2+b)*(i+2)*(i+3) ≤ n^2*(i+3)
  have h₁ : a^2*(i+2)*(i+3) ≤ n^2 := by
    rw [mul_assoc]
    rw [sq (i+3)] at ha
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (i+3) (show i+2 ≤ i+3 by omega))).trans ha
  linarith only [h₁,Nat.mul_le_mul_right (i+2) hb]

theorem tail (n k : ℕ) :
    (∑ i ∈ range k, (n/(i+3))^2) + n^2/(k+2) ≤ n^2/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    rw [show k+1+2 = k+3 by omega]
    have := reciprocal n k
    omega

theorem large (n : ℕ) : n^2 ≤ 8*(steps n).card := by
  classical
  let thin := Icc 1 n ×ˢ Icc 1 (n/8)
  let many := (range n).biUnion (fun i => scaled n (i+3))
  have cover : box n ⊆ steps n ∪ thin ∪ scaled n 2 ∪ many := by
    intro p hp
    obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) := by
      simpa only [box,mem_product,mem_Icc] using hp
    simp only [mem_union]
    by_cases ht : n ≤ 8*p.2
    · by_cases h : p.1.Coprime p.2
      · exact .inl (.inl (.inl (mem_filter.mpr ⟨hp,h,ht⟩)))
      let g := p.1.gcd p.2
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
      have hg' : g ≠ 1 := h
      have hs := scale_mem hp hg (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
      by_cases h₂ : g = 2
      · exact .inl (.inr (h₂ ▸ hs))
      have hl : g ≤ n := (Nat.le_of_dvd hu (Nat.gcd_dvd_left ..)).trans hu'
      right
      exact mem_biUnion.mpr ⟨g-3,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega : 3 ≤ g)]; exact hs⟩
    · exact .inl (.inl (.inr (mem_product.mpr ⟨mem_Icc.mpr ⟨hu,hu'⟩,mem_Icc.mpr ⟨hv,by omega⟩⟩)))
  have ht : 8*thin.card ≤ n^2 := by
    simp only [thin,card_product,Nat.card_Icc,Nat.add_sub_cancel]
    rw [← mul_assoc,mul_comm 8 n,mul_assoc,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have hm : many.card ≤ n^2/2 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => scaled_le n (i+3))).trans ?_)
    exact (Nat.le_add_right ..).trans (tail n n)
  have h₂ : 4*(scaled n 2).card ≤ n^2 := by
    refine (Nat.mul_le_mul_left 4 (scaled_le n 2)).trans ?_
    rw [show 4 = 2^2 by decide,← mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_div_le ..) 2
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hc' := card_union_le (steps n ∪ thin) (scaled n 2)
  have hc'' := card_union_le (steps n) thin
  rw [card_box] at hc
  omega

end Unlayered.Chain
