import OnlineReachabilityPreservers.BeaconOdds

/-! An asymmetric coloring estimate for simultaneous row and vertex constraints. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
open Finset Ledger
variable {I R T : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype T]
  {b : ℕ} [NeZero b]

def active (f : I → Fin b) (i : I) : Fin 2 := if f i = 0 then 1 else 0

open scoped Classical in
theorem pay (A B : Finset I) (small : A.card ≤ 4) (few : 2*B.card ≤ b) (off : Disjoint A B) :
    Fintype.card (I → Fin b) ≤ 2*b^4 *
      ∑ f : I → Fin b, if See (active f) A B then 1 else 0 := by
  classical
  let colors (i : I) : Finset (Fin b) := if i ∈ A then {0} else univ.erase 0
  have eq (f : I → Fin b) : (∀ i ∈ A ∪ B, f i ∈ colors i) ↔ See (active f) A B := by
    constructor
    · intro h
      refine ⟨fun i m => ?_,fun i m => ?_⟩
      · have z := h i (mem_union_left _ m)
        simp [colors,m] at z
        simp [active,z]
      have no : i ∉ A := fun a => disjoint_left.mp off a m
      have z := h i (mem_union_right _ m)
      simp [colors,no] at z
      simp [active,z]
    rintro ⟨l,r⟩ i hi
    by_cases m : i ∈ A
    · have z := l i m
      simp [active] at z
      simp [colors,m,z]
    have z := r i ((mem_union.mp hi).resolve_left m)
    simp [active] at z
    simp [colors,m,z]
  have prod : (∏ i ∈ A ∪ B, (colors i).card) = (b-1)^B.card := by
    rw [prod_union off]
    have first : (∏ i ∈ A, (colors i).card) = 1 :=
      prod_eq_one fun i m => by simp [colors,m]
    rw [first,one_mul]
    exact (prod_congr rfl (g := fun _ => b-1) fun i m => by
      have no : i ∉ A := fun a => disjoint_left.mp off a m
      simp [colors,no,card_erase_of_mem]).trans (by simp)
  have cnt := Peel.selection_count (fun i => (colors i).card) colors (fun _ => rfl) (A ∪ B)
  simp only [eq,prod,card_union_of_disjoint off,pow_add] at cnt
  have pos := NeZero.pos b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (b-1)^B.card by
    by_cases z : B.card = 0
    · simp [z]
    have : 0 < b-1 := by omega
    positivity)
  rw [← cnt,← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ b^4*(2*(b-1)^B.card) := Nat.mul_le_mul (Nat.pow_le_pow_right pos small) (odds pos few)
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour.Beacon
