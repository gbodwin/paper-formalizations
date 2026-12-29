import ReachabilityPreservers.LayerCert
namespace ReachabilityPreservers.Short
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def common (y : I → ℚ) := ∏ i, (y i).den
def clear (y : I → ℚ) (i : I) := common y / (y i).den * (y i).num.toNat

theorem common_pos (y : I → ℚ) : 0 < common y := prod_pos fun _ _ => Rat.den_pos _

theorem clear_eq {y : I → ℚ} (nn : ∀ i, 0 ≤ y i) (i : I) :
    (clear y i:ℚ) = common y * y i := by
  have l : (y i).den ∣ common y := dvd_prod_of_mem _ (mem_univ _)
  have h := Nat.div_mul_cancel l
  have e : ((y i).num.toNat:ℚ) = (y i).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (nn i))
  rw [clear,Nat.cast_mul,e,← Rat.den_mul_eq_num,← mul_assoc,← Nat.cast_mul,h]

omit [Fintype J] in
theorem cleared {A : J → I → ℤ} {d : I} {y : I → ℚ} (n : Norm A d y) :
    Sol A d (clear y) := by
  constructor
  · have g := clear_eq n.2.1 d
    rw [n.1,mul_one] at g
    exact (Nat.cast_injective (R := ℚ) g).symm ▸ common_pos y
  intro j
  have e : (dot (A j) (clear y):ℚ) = (common y:ℚ)*val (A j) y := by
    unfold dot val
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [clear_eq n.2.1];ring
  rw [n.2.2,mul_zero] at e
  exact_mod_cast e

theorem clear_bound {y : I → ℚ} {b : ℕ}
    (w : ∀ i, (y i).den ≤ 2^b ∧ (y i).num.natAbs ≤ 2^b) (i : I) :
    clear y i ≤ 2^(b*(Fintype.card I+1)) := by
  have e : common y ≤ 2^(b*Fintype.card I) := by
    rw [pow_mul]
    simpa [common] using prod_le_prod (s := univ) (f := fun i => (y i).den)
      (g := fun _ => 2^b) (fun j _ => (w j).1)
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans e) (by have := (w i).2;omega)

namespace LP
variable [DecidableEq J] {L : LP I J} {y : Col I J → ℚ}

theorem accepted (h : test L.system none y = true) : L.accept (clear y) = true :=
  by
    have g : Norm L.system none y := by unfold Norm; exact of_decide_eq_true h
    exact decide_eq_true (cleared g)
end LP
end ReachabilityPreservers.Short
