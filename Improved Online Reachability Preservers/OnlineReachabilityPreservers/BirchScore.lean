import OnlineReachabilityPreservers.BirchCells
import OnlineReachabilityPreservers.LarchBudget

/-! A score that pays the two lower caps and an explicit retention factor. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Birch
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
open Larch
variable {U : Finset (I × V)} {k r d M : ℕ} {half : Bool}

def Pays (rows : I → List V) (half : Bool) (k M : ℕ) (U : Finset (I × V)) : Prop :=
  61*(M : ℝ) ≤ 120 * value U (supports rows half k U)

theorem mean (safe : localOrderAdmissible half r rows)
    (large : 5*M ≤ 6*U.card)
    (cost : ∑ e ∈ supports rows half k U, e.card ≤ d*U.card)
    (enough : 61 ≤ 100*rate (2*r+1) d) : Pays rows half k M U := by
  have edges (e) (m : e ∈ supports rows half k U) : 2*r+1 ≤ w e := by
    have := (lengths m safe).1
    unfold w
    omega
  have ratio : 5*(M : ℝ) ≤ 6*U.card := by exact_mod_cast large
  unfold Pays
  linarith only [ratio,mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg (α := ℝ) U.card),
    average (fun _ => inside) edges cost]

theorem selection (h : Pays rows half k M U) :
    ∃ S ⊆ U, 61*M ≤ 120*S.card ∧ ∀ e ∈ supports rows half k U, ¬ e ⊆ S := by
  classical
  have pos (e) (m : e ∈ supports rows half k U) : e.Nonempty := by
    obtain ⟨_,d,_,b,_,rfl⟩ := mem_filter.mp m
    exact card_pos.mp (by rw [size];omega)
  obtain ⟨S,sub,le,ok⟩ := independent (fun _ => inside) pos
  have enough : 61*(M : ℝ) ≤ 120*S.card := h.trans (mul_le_mul_of_nonneg_left le (by norm_num))
  exact ⟨S,sub,by exact_mod_cast enough,ok⟩

end OnlineReachabilityPreservers.Birch
