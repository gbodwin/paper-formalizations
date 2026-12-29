import PathDiscrepancy.ErdosGrid
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! Primitive positive direction counts for the full-grid obstruction.
The tail estimate uses only integer arithmetic, summing the telescoping
majorant 1/(d(d-1)) after the term at d=2. -/
namespace PathDiscrepancy.Square
open Finset

def bill (H n : ℕ) := ∑ i ∈ range n, (H / (i+2))^2

theorem telescope (H n : ℕ) (pos : 1 ≤ n) :
    4*bill H n*(n+1) + 4*H^2 ≤ 3*H^2*(n+1) := by
  induction n,pos using Nat.le_induction with
  | base =>
    have b := Nat.pow_le_pow_left (Nat.div_mul_le_self H 2) 2
    simp only [bill,sum_range_one,zero_add]
    nlinarith
  | succ n _ ih =>
    have b : (H/(n+2))^2*(n+1)*(n+2) ≤ H^2 := by
      rw [mul_assoc]
      apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show n+1 ≤ n+2 by omega))).trans
      rw [← sq,← mul_pow]
      exact Nat.pow_le_pow_left (Nat.div_mul_le_self H _) _
    have e : bill H (n+1) = bill H n + (H/(n+2))^2 := sum_range_succ _ n
    rw [e]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    linarith only [Nat.mul_le_mul_right (n+2) ih,b]

theorem bill_bound (H : ℕ) : 4 * bill H H ≤ 3*H^2 := by
  by_cases p : 1 ≤ H
  · exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans (telescope H H p))
      (Nat.succ_pos H)
  rw [show H = 0 by omega]
  simp [bill]

abbrev Pair := ℕ × ℕ
def box (H : ℕ) := Icc 1 H ×ˢ Icc 1 H
def primitive (H : ℕ) := (box H).filter fun d => Nat.Coprime d.1 d.2
def band (L H : ℕ) := primitive H \ box L

theorem count (H : ℕ) : (box H).card = H^2 := by
  simp [box,Nat.card_Icc,pow_two]

theorem reduction {x d H : ℕ} (pos : 1 ≤ x) (le : x ≤ H) (dvd : d ∣ x) (pd : 0 < d) :
    x / d ∈ Icc 1 (H/d) ∧ d * (x/d) = x := by
  rw [mem_Icc]
  exact ⟨⟨Nat.div_pos (Nat.le_of_dvd pos dvd) pd,Nat.div_le_div_right le⟩,
    Nat.mul_div_cancel' dvd⟩

theorem primitive_bound (H : ℕ) : H^2 ≤ 4*(primitive H).card := by
  let scaled := fun i : ℕ => (box (H/(i+2))).image fun d => ((i+2)*d.1,(i+2)*d.2)
  have sub : box H ⊆ primitive H ∪ (range H).biUnion scaled := by
    intro d hd
    by_cases e : Nat.Coprime d.1 d.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,e⟩)
    have a := mem_Icc.mp (mem_product.mp hd).1
    have b := mem_Icc.mp (mem_product.mp hd).2
    let g := d.1.gcd d.2
    have pg : 0 < g := Nat.gcd_pos_of_pos_left _ a.1
    have le : g ≤ H := (Nat.le_of_dvd a.1 (Nat.gcd_dvd_left _ _)).trans a.2
    have ne : g ≠ 1 := e
    obtain ⟨m,hx⟩ := reduction a.1 a.2 (Nat.gcd_dvd_left d.1 d.2) pg
    obtain ⟨n,hy⟩ := reduction b.1 b.2 (Nat.gcd_dvd_right d.1 d.2) pg
    refine mem_union_right _ (mem_biUnion.mpr ⟨g-2,mem_range.mpr (by omega),?_⟩)
    unfold scaled
    rw [show g-2+2 = g by omega]
    exact mem_image.mpr ⟨(d.1/g,d.2/g),mem_product.mpr ⟨m,n⟩,Prod.ext hx hy⟩
  have hi : ((range H).biUnion scaled).card ≤ bill H H :=
    card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans_eq (count _))
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [count] at b
  have q := bill_bound H
  omega

theorem band_count (L H : ℕ) : H^2 ≤ 4 * ((band L H).card + L^2) := by
  apply (primitive_bound H).trans
  rw [← count L]
  exact Nat.mul_le_mul_left _ (le_trans (card_le_card (show primitive H ⊆ band L H ∪ box L from
    fun x h => by by_cases p : x ∈ box L
                  · exact mem_union_right _ p
                  exact mem_union_left _ (mem_sdiff.mpr ⟨h,p⟩))) (card_union_le _ _))

end PathDiscrepancy.Square
