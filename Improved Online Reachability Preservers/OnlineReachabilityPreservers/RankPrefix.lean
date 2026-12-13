import OnlineReachabilityPreservers.RankScheduleCode
import Mathlib.Data.Fin.Tuple.Sort

/-! Sort the distances below the top scale. Stop at the first one
outside its individual allowance. The rest all fit the base cell. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankPrefix
open Finset
open RankSchedule (Digit digit height zoom)
variable {q T : ℕ}

def weight (i j : ℕ) := if j < i then 2^j else 0

def room (T i j : ℕ) := if j < i then T^(2^j) else 0

theorem total (q i : ℕ) (fit : i ≤ q) :
    (∑ j : Fin q, weight i j.val) + 1 = 2^i := by
  induction q generalizing i with
  | zero => simp [Nat.eq_zero_of_le_zero fit]
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases e : i ≤ q
    · simpa [weight,e.not_gt] using ih i e
    have eq : i = q+1 := by omega
    subst i
    have first : (∑ j : Fin q, weight (q+1) j.val) = ∑ j : Fin q, weight q j.val := by
      apply sum_congr rfl
      intro j _
      simp [weight,j.isLt,Nat.lt_succ_of_lt j.isLt]
    simp only [Fin.val_castSucc,Fin.val_last,first]
    rw [pow_succ,show weight (q+1) q = 2^q by simp [weight]]
    have := ih q le_rfl
    omega

theorem stop (f : Fin q → ℕ) (T : ℕ) :
    ∃ (σ : Equiv.Perm (Fin q)) (i : Fin (q+1)), ∀ j : Fin q,
      f (σ j) < T^(2^i.val) → f (σ j) < room T i.val j.val := by
  classical
  let σ := Tuple.sort f
  let ok (i : ℕ) := ∀ j : Fin q, i ≤ j.val → T^(2^i) ≤ f (σ j)
  have endok : ok q := fun j h => False.elim (j.isLt.not_ge h)
  have live : ∃ i, ok i := ⟨q,endok⟩
  let i := Nat.find live
  refine ⟨σ,⟨i,Nat.lt_succ_of_le (Nat.find_min' live endok)⟩,?_⟩
  intro j small
  have lt : j.val < i := lt_of_not_ge fun h => small.not_ge (Nat.find_spec live j h)
  change f (σ j) < room T i j.val
  rw [room,ite_eq_left lt]
  by_contra! bad
  apply Nat.find_min live lt
  intro z le
  exact bad.trans (Tuple.monotone_sort f (show j ≤ z from le))

abbrev Code (q T : ℕ) := Σ i : Fin (q+1),
  Fin (T^(2^q - 2^i.val)) × Equiv.Perm (Fin q) × ((j : Fin q) → Digit (room T i.val j.val))

def budget (q T : ℕ) := (q+1)*(Nat.factorial q * 6^q * T^(2^q-1))

theorem count (pos : 0 < T) : Fintype.card (Code q T) ≤ budget q T := by
  rw [Fintype.card_sigma]
  apply le_trans _ (show (∑ _i : Fin (q+1), Nat.factorial q * 6^q * T^(2^q-1)) ≤ budget q T by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; exact le_rfl)
  apply sum_le_sum
  intro i _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_pi]
  have bound (j : Fin q) (_ : j ∈ univ) :
      Fintype.card (Digit (room T i.val j.val)) ≤ 6 * T ^ weight i.val j.val := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have : 0 < T ^ (2^j.val) := pow_pos pos _
    unfold room weight
    split <;> first | omega | simp
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prod_le_prod bound))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
  have fit := Nat.le_of_lt_succ i.isLt
  have a := total q i.val fit
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) fit
  rw [show 2^q-1 = 2^q-2^i.val + ∑ j : Fin q, weight i.val j.val by omega,pow_add]
  ring

end OnlineReachabilityPreservers.RankPrefix
