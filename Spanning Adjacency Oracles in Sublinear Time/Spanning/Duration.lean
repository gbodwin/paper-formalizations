import Spanning.Timed

namespace Spanning.Sampling.Machine
open Finset State Lottery
variable {n : ℕ} {I : Input n} {m : Machine n} {z : RunState (Vertex n)}
  {L R j : ℕ}

/-- Comparison for every outcome event. Slippage at a trial deadline
is bounded before conditioning on the eventual returned edge. -/
theorem time_compare (o : Order n) (large : n ≤ 2^L)
    (short : 2^(L-1) ≤ Fintype.card (Vertex n))
    (rp : 0 < R) (jp : 0 < j)
    (P : Outcome n → Prop) [DecidablePred P] (fuel : ℕ)
    (v : Valid m I z.cur z.b) (d u t : ℕ) :
    timed I o L R j large P fuel z m v d u t ≤
      Dice.prob P (execute I o L R j fuel z m d u) + err (credits L z*(3*R*j)) t := by
  induction fuel generalizing z m d u t with
  | zero => exact le_add_of_nonneg_right (err_pos _ _)
  | succ k ih =>
    rw [timed,execute]
    by_cases lt : z.b < L
    · rw [dite_eq_left lt,ite_eq_left lt]
      dsimp only
      have cost := Nat.mul_le_mul_right (3*R*j) (charge_advance lt short)
      rw [Nat.add_mul] at cost
      by_cases live : (pool I.graph z.cur z.b).Nonempty
      · rw [dite_eq_left live,dite_eq_left (batch_live live _),Dice.prob]
        let a := actual v.data.group large live
        let len := lengthAt R j z.b
        let B := credits L z*(3*R*j)
        let go := fun w : Fin len → Edge n =>
          let e := first (tests I m z.b) w
          let x := transition m I o z.b e
          execute I o L R j k (take z e) x.1 (d+len) (u+x.2)
        let g := fun w => Dice.prob P (go w)
        have h : len ≤ B := (charge_length R j z.b).trans
          ((Nat.le_add_left _ _).trans cost)
        have eq : credits L z*(3*R*j) = B-len+len := (Nat.sub_add_cancel h).symm
        conv_rhs => arg 2; arg 1; rw [eq]
        apply Lottery.batch_bound (a := a) (m := len) (d := B-len) (f := g)
        · intro w _
          exact (Dice.prob_unit P (go w)).1
        · intro w _ t'
          let e := first (tests I m z.b) w
          have cap : credits L (take z e)*(3*R*j) ≤ B-len := by
            have q := Nat.mul_le_mul_right (3*R*j)
              (charge_tape (G := I.graph) lt short w)
            rw [Nat.add_mul] at q
            have c := charge_length R j z.b
            unfold e B len
            rw [v.test_eq]
            omega
          have ind := ih (v.next_ok o lt w) (d+len)
            (u+(transition m I o z.b e).2) t'
          exact ind.trans (add_le_add_right (err_mono cap _) _)
      · have pos : 0 < lengthAt R j z.b := Nat.mul_pos
          (Nat.mul_pos (Nat.succ_pos _) rp) jp
        rw [dite_eq_right live,dite_eq_right (batch_void live pos)]
        have cap := (Nat.le_add_right _ _).trans cost
        exact (ih (v.rebuild o) d (u+2*n) t).trans (add_le_add_right (err_mono cap _) _)
    · rw [dite_eq_right lt,ite_eq_right lt]
      exact le_add_of_nonneg_right (err_pos _ _)

end Spanning.Sampling.Machine
