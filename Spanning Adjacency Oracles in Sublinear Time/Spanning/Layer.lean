import Spanning.Dilute

namespace Spanning.State
open Finset
variable {V A : Type} [DecidableEq V] [Fintype V]
  {G H : Graph V} {t L M R j fuel : ℕ} {z : RunState V}

def layer (G H : Graph V) (L Q j : ℕ) (next : RunState V → Dice A) :
    ℕ → RunState V → Dice A
| 0, z => next z
| fuel+1, z =>
  if z.b < L then
    let E := tapes (pool G z.cur z.b) (lengthAt Q j z.b)
    if h : E.Nonempty then
      .roll E h fun w => layer G H L Q j next fuel
        (take z (first (successes H z.cur z.b) w))
    else layer G H L Q j next fuel (advance z)
  else next z

theorem protected_step (v : Valid H M L (fuel+1) z) (lt : z.b < L)
    {Q : ℕ} {w : Fin (lengthAt Q j z.b) → V × V}
    (hw : w ∈ tapes (pool G z.cur z.b) (lengthAt Q j z.b))
    (safe : w ∉ spoiled G H M Q j z) :
    Valid H M L fuel (take z (first (successes H z.cur z.b) w)) := by
  cases h : first (successes H z.cur z.b) w with
  | some e => exact v.change (first_some h)
  | none =>
    apply v.advance lt
    by_contra! bad
    apply safe
    rw [spoiled,ite_eq_left bad]
    exact mem_filter.mpr ⟨hw,first_none h⟩

theorem layer_bound (p : Parameters V L M R) (j : ℕ) (h : Residual G H t)
    (P : A → Prop) [DecidablePred P] (next : RunState V → Dice A) (d : ℕ)
    (finish : ∀ u : ℕ × RunState V, Valid H M L u.1 u.2 → u.2.b = L →
      Dice.prob P (next u.2) * ((2^j : ℕ) : ℚ) ≤ d) (v : Valid H M L fuel z) :
    Dice.prob P (layer G H L ((t+1)*R) j next fuel z) * ((2^j : ℕ) : ℚ) ≤
      ((d+fuel : ℕ) : ℚ) := by
  induction fuel generalizing z with
  | zero =>
    have room := v.room
    have ix := v.index
    exact finish (0,z) v (by change z.b = L; omega)
  | succ k ih =>
    rw [layer]
    split
    · rename_i lt
      dsimp only
      split
      · rename_i live
        have sub : spoiled G H M ((t+1)*R) j z ⊆
            tapes (pool G z.cur z.b) (lengthAt ((t+1)*R) j z.b) := by
          unfold spoiled
          split
          · exact filter_subset _ _
          · exact empty_subset _
        conv_rhs => rw [← Nat.add_assoc,Nat.cast_add _ 1,Nat.cast_one]
        apply Dice.step P live _ (2^j) (d+k) (dilute_bound h v p j) sub
        intro w hw hs
        exact ih (protected_step v lt hw hs)
      · rename_i empty
        have sub := inc_sub h z
        rw [no_tapes empty] at sub
        have ok : (successes H z.cur z.b).card ≤ M := by
          simpa using le_trans (card_le_card sub) (show (∅ : Graph V).card ≤ M by simp)
        exact le_trans (ih (v.advance lt ok)) (Nat.cast_le.mpr (by omega))
    · rename_i done
      have ix := v.index
      exact (finish (k+1,z) v (by change z.b = L; omega)).trans (Nat.cast_le.mpr (by omega))

end Spanning.State
