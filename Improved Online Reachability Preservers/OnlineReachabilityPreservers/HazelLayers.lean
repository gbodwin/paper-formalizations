import OnlineReachabilityPreservers.HazelTable

/-! The proof uses ordered residues only for two disjoint positive gaps. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {q : ℕ} [Fact (Nat.Prime q)] {i j k l : Fin q}

def tick (i : Fin q) : ZMod q := (i.val : ZMod q)

theorem gap (ij : i < j) : tick j - tick i ≠ 0 := by
  intro e
  unfold tick at e
  rw [← Nat.cast_sub ij.le,CharP.cast_eq_zero_iff (ZMod q) q] at e
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt ij) ((Nat.sub_le _ _).trans_lt j.isLt) e

theorem spaced (ij : i < j) (jk : j ≤ k) (kl : k < l) :
    tick j-tick i + (tick l-tick k) ≠ 0 := by
  intro e
  unfold tick at e
  rw [← Nat.cast_sub ij.le,← Nat.cast_sub kl.le,← Nat.cast_add,
    CharP.cast_eq_zero_iff (ZMod q) q] at e
  have h : j.val ≤ k.val := jk
  have h' : i.val < j.val := ij
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) e

end OnlineReachabilityPreservers.Hazel
