import LightEFTSpanners.CorrectedLaminarOwners

/-! Each active edge gives x to each endpoint and 1-2x to the pair.
The subtree share is one for internal edges and x for crossing edges.
The corresponding signed coefficients recover the original cut rows. -/
namespace LightEFTSpanners.HalfSupport
noncomputable section
open Finset
variable {U I : Type*} [Fintype I]
attribute [local instance] Classical.propDecidable

def Cross (S : Finset U) (u v : U) : Prop :=
  (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)

def share (L : Finset (Finset U)) (S : Finset U) (u v : U) (x : ℚ) :=
  owner L S u u * x + owner L S v v * x + owner L S u v * (1-2*x)

def coeff (L : Finset (Finset U)) (S : Finset U) (u v : U) :=
  owner L S u u + owner L S v v - 2*owner L S u v

def credit (a b : I → U) (x : I → ℚ) (L : Finset (Finset U)) (S : Finset U) :=
  ∑ i, share L S (a i) (b i) (x i)

def row (a b : I → U) (x : I → ℚ) (S : Finset U) :=
  ∑ i, mark (Cross S (a i) (b i)) * x i

def Active (x : I → ℚ) := ∀ i, 0 < x i ∧ 2*x i < 1

variable {a b : I → U} {x : I → ℚ} {L : Finset (Finset U)} {S : Finset U}

theorem mark_le_one (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num

theorem share_nonneg {r : ℚ} (hr : 0 < r ∧ 2*r < 1) (u v : U) :
    0 ≤ share L S u v r :=
  add_nonneg (add_nonneg (mul_nonneg owner_nonneg hr.1.le) (mul_nonneg owner_nonneg hr.1.le))
    (mul_nonneg owner_nonneg (sub_nonneg.mpr hr.2.le))

theorem share_zero {r : ℚ} (hr : 0 < r ∧ 2*r < 1) (u v : U)
    (h : share L S u v r = 0) : coeff L S u v = 0 := by
  unfold share coeff owner mark at *
  split_ifs at * <;> linarith

theorem credit_nonneg (hx : Active x) : 0 ≤ credit a b x L S :=
  sum_nonneg fun i _ => share_nonneg (hx i) _ _

theorem coeff_of_inactive (hx : Active x) (h : ¬ 0 < credit a b x L S) (i : I) :
    coeff L S (a i) (b i) = 0 := by
  apply share_zero (hx i)
  exact le_antisymm ((single_le_sum (f:=fun j => share L S (a j) (b j) (x j))
    (fun j _ => share_nonneg (hx j) _ _) (mem_univ i)).trans (le_of_not_gt h))
    (share_nonneg (hx i) _ _)

theorem budget {r : ℚ} (hr : 0 < r ∧ 2*r < 1) (L : Finset (Finset U)) (u v : U) :
    ∑ S ∈ L, share L S u v r ≤ 1 := by
  simp only [share,sum_add_distrib,← sum_mul,owners_sum L L Subset.rfl]
  have h1 := mul_le_mul_of_nonneg_right
    (mark_le_one (∃ T ∈ L, Owns L T u u)) hr.1.le
  have h2 := mul_le_mul_of_nonneg_right
    (mark_le_one (∃ T ∈ L, Owns L T v v)) hr.1.le
  have h3 := mul_le_mul_of_nonneg_right
    (mark_le_one (∃ T ∈ L, Owns L T u v)) (sub_nonneg.mpr hr.2.le)
  linarith

variable [DecidableEq U]

theorem subtree_share (hl : Laminar L) (hs : S ∈ L) (u v : U) (r : ℚ) :
    ∑ T ∈ below L S, share L T u v r =
      mark (u ∈ S ∧ v ∈ S) + mark (Cross S u v) * r := by
  simp only [share,sum_add_distrib,← sum_mul,owner_subtree hl hs]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [mark,Cross,hu,hv]
  ring

theorem subtree_coeff (hl : Laminar L) (hs : S ∈ L) (u v : U) :
    ∑ T ∈ below L S, coeff L T u v = mark (Cross S u v) := by
  simp only [coeff,sum_add_distrib,sum_sub_distrib,← mul_sum,owner_subtree hl hs]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> norm_num [mark,Cross,hu,hv]

theorem subtree_credit (hl : Laminar L) (hs : S ∈ L) (a b : I → U) (x : I → ℚ) :
    ∑ T ∈ below L S, credit a b x L T =
      (∑ i, mark (a i ∈ S ∧ b i ∈ S)) + row a b x S := by
  unfold credit
  rw [sum_comm]
  simp only [subtree_share hl hs,sum_add_distrib,row]

end
end LightEFTSpanners.HalfSupport
