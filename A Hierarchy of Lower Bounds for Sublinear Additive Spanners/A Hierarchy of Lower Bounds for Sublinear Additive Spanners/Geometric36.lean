import Uniform36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Geometric36
open Balanced
variable {V : Type} [Fintype V] {n K R i : ℕ}

/-- Use twice the radius only in the sampling law. The distances paid in
the actual construction use R, so each higher charge gets a binary discount. -/
def discount (i : ℕ) : ℝ := if i ≤ 1 then 1 else (1/2:ℝ)^i

theorem price_identity (G : Graph V) (K i : ℕ) (hr : 4 ≤ R) (s : History V) :
    (price G K (R-4) i s:ℝ) = discount i * (price G K (2*R-4) i s:ℝ) := by
  simp only [price,Nat.cast_mul,← mul_assoc]
  congr 1
  simp only [discount,factor,Nat.sub_add_cancel hr,Nat.sub_add_cancel (by omega : 4 ≤ 2*R)]
  split
  · simp
  push_cast
  rw [← mul_pow]
  ring

theorem layer (G : Graph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R)
    (hi : i ≤ K) :
    let n := Fintype.card V
    chain (p n K (2*R)) K (fun s => (price G K (R-4) i s:ℝ)) ≤
      discount i * Z n K (2*R) := by
  intro n
  simp_rw [price_identity G K i hr]
  rw [homogeneous,← size_eq (by omega : 4 ≤ 2*R)]
  apply mul_le_mul_of_nonneg_left _ (by unfold discount; split <;> positivity)
  rcases hi.eq_or_lt with rfl|l
  · exact Promote.last G hn (by unfold sizeTerm; positivity) (last_quota hn (by omega) _)
  exact before_last G hn (by unfold sizeTerm; positivity) l

theorem total (k : ℕ) : ∑ i ∈ range k, discount i ≤ 5/2 := by
  have t : ∑ i ∈ range k, discount i ≤ 5/2 - 2*(1/2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      by_cases h : k ≤ 1
      · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
          norm_num [sum_range_succ,discount]
      rw [discount,ite_eq_right h,pow_succ]
      linarith
  exact t.trans (sub_le_self _ (by positivity))

theorem expected (G : Graph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    let n := Fintype.card V
    chain (p n K (2*R)) K (fun s => (Promote.bill G K (R-4) s:ℝ)) ≤
      (K+2:ℝ)*n + (15/2)*Z n K (2*R) := by
  intro n
  let P := p n K (2*R)
  have z : 0 ≤ Z n K (2*R) := by rw [← size_eq (by omega : 4 ≤ 2*R)];unfold sizeTerm;positivity
  have t : (∑ i ∈ range (K+1), chain P K (fun s => (price G K (R-4) i s:ℝ))) ≤
      5/2 * Z n K (2*R) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (total (K+1)) z)
    rw [sum_mul]
    exact sum_le_sum fun i hi => layer G hn hk hr (by simpa using hi)
  have h := layer G hn hk hr (by omega : 1 ≤ K)
  simp only [discount,le_refl,↓reduceIte,one_mul] at h
  simp only [Promote.bill,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  rw [linear P K (fun s => ((K:ℝ)+2)*n + 5*(price G K (R-4) 1 s:ℝ))
      (fun s => ∑ i ∈ range (K+1), (price G K (R-4) i s:ℝ)),
    linear P K (fun _ => ((K:ℝ)+2)*n) (fun s => 5*(price G K (R-4) 1 s:ℝ)),
    constant,homogeneous P K 5 (fun s => (price G K (R-4) 1 s:ℝ)),
    sum_chain P K (K+1) (fun i s => (price G K (R-4) i s:ℝ))]
  change chain P K (fun s => (price G K (R-4) 1 s:ℝ)) ≤ Z n K (2*R) at h
  linarith only [t,h]
end Geometric36
end
