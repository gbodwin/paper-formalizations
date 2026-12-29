import PathDiscrepancy.Induced
import PathDiscrepancy.PrivateRate
import PathDiscrepancy.PlanarTables

/-! The p = n log₂ n convention. The ordinary sampling hypothesis gives
floor(log₂ n). State the exact power-of-two subsequence hypothesis separately. -/
namespace PathDiscrepancy.Grid.Dyadic
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {k : ℕ}

def DyadicSampling (R : Type*) [Field R] [LinearOrder R] :=
  ∀ m : ℕ, ∃ a ≥ m, Nonempty (Sample R (2^a))

theorem six_ten (ext : DyadicSampling R) (m : ℕ) :
    ∃ k b : ℕ, m ≤ total k ∧ total k = 2^b ∧ Nonempty (Induced R k b) := by
  obtain ⟨a,ha,⟨s⟩⟩ := ext (max m 32)
  let k := 2^a
  let b := 20 + k*2 + a*2
  have lt : a < k := Nat.lt_two_pow_self
  have large : 32 ≤ k := by omega
  have low : total k = 2^b := exact_log a
  have high : total k < 2^(b+1) := low.trans_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (Nat.lt_succ_self _))
  obtain ⟨h,P,sel⟩ := select_rows large s low.ge high
  exact ⟨k,b,(show m ≤ k by omega).trans ((Nat.lt_two_pow_self).le.trans (logs large).1),
    low,induce (by unfold b; omega) h sel⟩

theorem six_ten_floor (ext : Sampling R) (m : ℕ) :
    ∃ k b : ℕ, m ≤ total k ∧ 2^b ≤ total k ∧ total k < 2^(b+1) ∧
    Nonempty (Induced R k b) := by
  obtain ⟨k,hk,⟨s⟩⟩ := ext (max m 32)
  have large : 32 ≤ k := by omega
  obtain ⟨j,gt,lo,hi⟩ := bits (logs large).1
  have high : total k < 2^(j-1+1) := by rw [Nat.sub_add_cancel (by omega)]; exact hi
  obtain ⟨h,P,sel⟩ := select_rows large s lo high
  exact ⟨k,j-1,(show m ≤ k by omega).trans ((Nat.lt_two_pow_self).le.trans (logs large).1),
    lo,high,induce (by omega) h sel⟩

end PathDiscrepancy.Grid.Dyadic
