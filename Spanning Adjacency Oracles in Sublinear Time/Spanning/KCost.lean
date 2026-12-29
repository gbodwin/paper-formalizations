import Spanning.Cascade

namespace Spanning.State
open Finset
variable {V A : Type} [DecidableEq V] [Fintype V] {L R j k t : ℕ}

/-- Total number of sampled edges on every live path, counting the entire
tape, including the unused suffix after the first successful sample. -/
inductive Draws (V A : Type) : Dice A → ℕ → Prop
| leaf (a : A) (budget : ℕ) : Draws V A (.done a) budget
| batch {m budget : ℕ} {E : Finset (Fin m → V × V)} {live : E.Nonempty}
    {next : (Fin m → V × V) → Dice A} :
    (∀ w ∈ E, Draws V A (next w) budget) →
    Draws V A (.roll E live next) (budget+m)
| weaken {D : Dice A} {a b : ℕ} : Draws V A D a → a ≤ b → Draws V A D b

theorem layer_draws (G H : Graph V) (short : 2^(L-1) ≤ Fintype.card V)
    (Q j fuel : ℕ) (z : RunState V) {next : RunState V → Dice A} {cap : ℕ}
    (tail : ∀ u, Draws V A (next u) cap) :
    Draws V A (layer G H L Q j next fuel z) (cap + credits L z * (3*Q*j)) := by
  induction fuel generalizing z with
  | zero => exact .weaken (tail _) (Nat.le_add_right _ _)
  | succ fuel ih =>
    rw [layer]
    split
    · rename_i lt
      have cost := Nat.mul_le_mul_right (3*Q*j) (charge_advance lt short)
      rw [Nat.add_mul] at cost
      have len := charge_length Q j z.b
      dsimp only
      split
      · let B := cap + credits L z * (3*Q*j)
        have fit : lengthAt Q j z.b ≤ B := by unfold B; omega
        apply Draws.weaken (a := B-lengthAt Q j z.b+lengthAt Q j z.b) _ (Nat.sub_add_cancel fit).le
        apply Draws.batch
        intro w _
        apply Draws.weaken (ih _)
        have a := Nat.mul_le_mul_right (3*Q*j) (charge_tape (G := H) lt short w)
        rw [Nat.add_mul] at a
        unfold B
        omega
      · apply Draws.weaken (ih _)
        omega
    · exact .weaken (tail _) (Nat.le_add_right _ _)

theorem cascade_draws (G H : Graph V) (short : 2^(L-1) ≤ Fintype.card V)
    (R j k t K : ℕ) (many : t+k ≤ K) {next : List (RunState V) → Dice A}
    (tail : ∀ zs, Draws V A (next zs) 0) :
    Draws V A (cascade G L R j k t H next)
      (k*((2*L+1)*Fintype.card V*(3*(K*R)*j))) := by
  induction k generalizing H t next with
  | zero => simpa [cascade] using tail []
  | succ k ih =>
    rw [cascade,Nat.succ_mul k]
    apply Draws.weaken (layer_draws _ _ short _ _ _ _
      (cap := k*((2*L+1)*Fintype.card V*(3*(K*R)*j))) _)
    · apply Nat.add_le_add_left
      apply Nat.mul_le_mul
      · simp only [credits,initial,Nat.sub_zero]
        calc
          _ ≤ L * (2 * Fintype.card V) + Fintype.card V := Nat.add_le_add_left (card_le_univ _) _
          _ = _ := by ring
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    · intro z
      apply ih _ _ (by omega)
      intro zs
      exact tail _

theorem k_sample_budget (G : Graph V) (hn : 1 < Fintype.card V) (R j k : ℕ) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    Draws V (List (RunState V)) (experiment G L R j k)
      (k*((2*L+1)*n*(3*(k*R)*j))) := by
  intro n L
  have short : 2^(L-1) ≤ Fintype.card V := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn).le
  exact cascade_draws G G short R j k 0 k (by omega) (fun _ => .leaf _ _)

end Spanning.State
