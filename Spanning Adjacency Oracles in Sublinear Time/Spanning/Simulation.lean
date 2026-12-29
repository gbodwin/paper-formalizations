import Spanning.Cost
import Spanning.Execution

namespace Spanning.Sampling.Machine
open Finset State

variable {n : ℕ} {I : Input n} {m : Machine n} {z : RunState (Vertex n)}
  {L R j fuel d u D U : ℕ}

theorem simulate (o : Order n) (v : Valid m I z.cur z.b)
    (short : 2^(L-1) ≤ Fintype.card (Vertex n))
    (cd : d + credits L z * (3*R*j) ≤ D)
    (cu : u + potential z.cur z.b L fuel ≤ U)
    (P : Outcome n → Prop) (Q : RunState (Vertex n) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (transfer : ∀ s x, Simulates I D U s x → P x → Q s) :
    Dice.prob P (execute I o L R j fuel z m d u) ≤
      Dice.prob Q (process I.graph L R j fuel z) := by
  have stop : ∀ (z : RunState (Vertex n)) (m : Machine n) d u, Valid m I z.cur z.b → d ≤ D → u ≤ U →
      Dice.prob P (.done ⟨m.oracle,d,u⟩) ≤ Dice.prob Q (.done z) := by
    intro z m d u valid xd xu
    by_cases bad : P ⟨m.oracle,d,u⟩
    · have b := transfer z _ ⟨valid.decode,xd,xu⟩ bad
      simp [Dice.prob,bad,b]
    · simpa only [Dice.prob,ite_eq_right bad] using (Dice.prob_unit Q (.done z)).1
  induction fuel generalizing z m d u with
  | zero => exact stop _ _ _ _ v (by omega) (by omega)
  | succ fuel ih =>
    rw [execute,process]
    split
    · rename_i lt
      dsimp only
      split
      · rw [Dice.prob,Dice.prob]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro w _
        rw [v.test_eq]
        let choice := first (successes I.graph z.cur z.b) w
        have legal : ∀ e, choice = some e → e ∈ successes I.graph z.cur z.b :=
          fun _ h => first_some h
        obtain ⟨ready,cap⟩ := v.progress o lt fuel z rfl rfl legal
        apply ih ready
        · have a := Nat.mul_le_mul_right (3*R*j)
            (charge_tape (G := I.graph) lt short w)
          rw [Nat.add_mul] at a
          have c := charge_length R j z.b
          rw [Nat.add_assoc,Nat.add_comm (lengthAt _ _ _)]
          exact (Nat.add_le_add_left ((Nat.add_le_add_left c _).trans a) _).trans cd
        · rw [Nat.add_assoc]
          exact (Nat.add_le_add_left cap _).trans cu
      · obtain ⟨ready,cap⟩ := v.progress o lt fuel z rfl rfl
          (choice := none) (by simp)
        simp only [take,transition] at cap ready
        apply ih ready
        · have a := Nat.mul_le_mul_right (3*R*j) (charge_advance lt short)
          rw [Nat.add_mul] at a
          omega
        · omega
    · exact stop _ _ _ _ v (by omega) (by omega)

end Spanning.Sampling.Machine
