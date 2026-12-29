import Spanning.Mass
import Mathlib.Data.Nat.Log

/-! Sample charges are derived from the lengths of the tapes in the actual
adaptive experiment. This counts even unused samples after a first success. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Worst-case budget on all live branches. -/
inductive Within : Dice (RunState V) → ℕ → Prop
| leaf (z : RunState V) (budget : ℕ) : Within (.done z) budget
| batch {m budget : ℕ} {E : Finset (Fin m → V × V)} {live : E.Nonempty}
    {next : (Fin m → V × V) → Dice (RunState V)} :
    m ≤ budget → (∀ w ∈ E, Within (next w) (budget-m)) →
    Within (.roll E live next) budget
| weaken {D : Dice (RunState V)} {a b : ℕ} : Within D a → a ≤ b → Within D b

theorem charge_length (R j b : ℕ) : lengthAt R j b ≤ 2^b*(3*R*j) := by
  unfold lengthAt
  have h : 2^(b+1)+1 ≤ 2^b*3 := by
    have := Nat.two_pow_pos b
    rw [pow_succ]
    omega
  exact (Nat.mul_le_mul_right j (Nat.mul_le_mul_right R h)).trans (le_of_eq (by ring))

theorem within (G : Graph V) {L : ℕ} (short : 2^(L-1) ≤ Fintype.card V)
    (R j fuel : ℕ) (z : RunState V) :
    Within (process G L R j fuel z) (credits L z * (3*R*j)) := by
  induction fuel generalizing z with
  | zero => exact .leaf _ _
  | succ k ih =>
    rw [process]
    split
    · rename_i lt
      have c := charge_advance lt short
      have cost := Nat.mul_le_mul_right (3*R*j) c
      rw [Nat.add_mul] at cost
      have cap := charge_length R j z.b
      dsimp only
      split
      · apply Within.batch (cap.trans (le_trans (Nat.le_add_left _ _) cost))
        intro w _
        apply Within.weaken (ih _)
        have a := Nat.mul_le_mul_right (3*R*j) (charge_tape (G := G) lt short w)
        rw [Nat.add_mul] at a
        omega
      · exact .weaken (ih _) (le_trans (Nat.le_add_right _ _) cost)
    · exact .leaf _ _

theorem sample_budget (G : Graph V) (hn : 1 < Fintype.card V) (R j : ℕ) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    Within (process G L R j (n+L) initial) ((2*L+1)*n*(3*R*j)) := by
  intro n L
  have short : 2^(L-1) ≤ Fintype.card V := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn).le
  apply Within.weaken (within G short R j _ _)
  apply Nat.mul_le_mul_right
  simp only [credits,initial,Nat.sub_zero]
  calc
    _ ≤ L * (2 * n) + n := Nat.add_le_add_left (card_le_univ _) _
    _ = _ := by ring

end Spanning.State
