import OnlineReachabilityPreservers.HalfSixCapacityTrim
import OnlineReachabilityPreservers.FullLengthBucketCleaning
/-! Common width selection and trimming without any half-exclusion hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
/-- Select a common length without a loss depending on the original
retention factor. The slot-to-mass ratio b controls the extra loss. -/
theorem full_capacity_trim {cutoff : ℕ} {J : Type*} [Fintype J] [LinearOrder J] {n p M W b r : ℕ}
    (pieces : J → List (Fin n)) (nd : ∀ j, (pieces j).Nodup)
    (free : BridgeFree (Before pieces) cutoff)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (wide : M/p ≤ W) (pb : 0 < b) (room : Fintype.card J * W ≤ b*(∑ j, (pieces j).length))
    (cap : ∀ j, (pieces j).length ≤ W)
    (mass : M ≤ r * ∑ j, (pieces j).length) (upper : (∑ j, (pieces j).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M ≤ (16*(r*(4*b)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have pw := (Nat.div_pos long hp).trans_le wide
  have supply : M ≤ 2*(p*W) := by
    have := Nat.mod_add_div M p
    have := Nat.mod_lt M hp
    have := Nat.mul_le_mul_left p wide
    have := Nat.le_mul_of_pos_right p pw
    omega
  obtain ⟨q,fit,e,h,_,big,keep⟩ := capacity_sample (fun j => (pieces j).length) pw pb room cap
    (upper.trans supply)
  have lower : M ≤ r*(4*b)*(q*h) := by
    rw [mul_assoc r]
    exact mass.trans (Nat.mul_le_mul_left _ keep)
  have hq : 0 < q := by
    by_contra! bad
    rw [show q = 0 from by omega,zero_mul,mul_zero] at lower
    omega
  let rows (i : Fin q) := (pieces (e i)).take h
  have sub (i) : (rows i).Sublist (pieces (e i)) := List.take_sublist ..
  have simple (i) := (sub i).nodup (nd _)
  have allowed : BridgeFree (Before rows) cutoff := by
    intro k hk
    refine ⟨fun b => (free hk).false (b.mapPaths e e.injective (fun i _ _ step =>
      listBefore_of_sublist (paths := fun j => pieces (e j)) (nd _) (sub i) step))⟩
  have len (i) : (rows i).length = h := by simp only [rows,List.length_take,min_eq_left (big i)]
  have total : (∑ i, (rows i).length) = q*h := by simp [len]
  have bounded : (∑ i, (rows i).length) ≤ M := by
    refine (sum_le_sum (fun i _ => (sub i).length_le)).trans ?_
    have image := sum_le_sum_of_subset (f := fun j => (pieces j).length)
      (subset_univ (univ.image e))
    rw [sum_image e.injective.injOn] at image
    exact image.trans upper
  rw [← total] at lower
  by_cases large : 4*n ≤ ∑ i, (rows i).length
  · have bound := regularization_list_output_average_full_of_length_bucket
      rows simple allowed (L := h) (by simpa using hn)
      (by simpa using large) (fun i => (len i).le)
      (by rw [total,Fintype.card_fin,mul_comm h q]; omega)
    simp only [Fintype.card_fin] at bound
    obtain ⟨v,hv,s,hs,out,good,legal,keep,ceil,caps⟩ := bound
    refine ⟨v,hv,s,hs.trans fit,out,good,legal,?_,ceil.trans bounded,caps⟩
    exact lower.trans ((Nat.mul_le_mul_left _ keep).trans_eq (by ring))
  have low : M ≤ 16*(r*(4*b))*max n p := calc
    _ ≤ r*(4*b)*(∑ i, (rows i).length) := lower
    _ ≤ r*(4*b)*(16*max n p) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  exact regularization_list_output_average_of_linear_mass_with_factor (k := cutoff) false
    hn hp dense long low

end OnlineReachabilityPreservers
