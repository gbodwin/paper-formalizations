import RNext
namespace GraphRegularity.Occ.Word
open Machine Machine.WL Cost
variable {n b : ℕ} {A : MatrixQ n} {α : ℚ}

structure Snapshot (n : ℕ) where
  current : Part (Fin n)
  best : Part (Fin n)
  score : ℚ

def dropLog (l : Log (Fin n)) : Snapshot n := ⟨l.current,l.best,l.score⟩
def advance (i : ℕ) (l : Snapshot n) (z : Part (Fin n) × ℚ) : Snapshot n :=
  let w := if i = 0 ∨ z.2 < l.score then (l.current,z.2) else (l.best,l.score)
  ⟨z.1,w.1,w.2⟩

def checkPrice (b : ℕ) := 10*(b+1)+7+4
def checkWord (i : ℕ) (l : Snapshot n) (z : Part (Fin n) × ℚ)
    (hl : Bits b (l.score:ℝ)) (hz : Bits b (z.2:ℝ)) :
    Bill (advance i l z) (checkPrice b) := by
  let t := lessEq (b+1) (rep l.score) (rep z.2)
  let w := if i = 0 ∨ ¬ t.1 = true then (l.current,z.2) else (l.best,l.score)
  have h := compare_spec (fits_bits hl) (fits_bits hz)
  refine ⟨⟨z.1,w.1,w.2⟩,t.2+4,?_,Nat.add_le_add_right h.2 _⟩
  simp only [advance,w,t,h.1,decide_eq_true_eq,not_le]

def repeatStep (n b U : ℕ) := stepCost n b U + checkPrice (nextWidth n b)

variable [NeZero n]
def repeatWord (q : OracleQ n) (U : ℕ) (mode : Bool) (ha : Sized b A)
    (hp : Bits b (α:ℝ)) : (i : ℕ) →
    Bill (dropLog (Occ.run (RR.config q U mode A α) i)) (i*repeatStep n b U)
  | 0 => ⟨⟨first _,first _,0⟩,0,rfl,Nat.zero_le _⟩
  | i+1 => by
    let l := repeatWord q U mode ha hp i
    let z := nextWord q U mode l.out.current ha hp
    have hl : Bits (nextWidth n b) (l.out.score:ℝ) := by
      rw [l.exactOut]; exact scoreBound q U mode ha hp i
    have hz : Bits (nextWidth n b) (z.out.2:ℝ) := by
      rw [z.exactOut]; exact nextBits q U mode _ ha hp
    let r := checkWord i l.out z.out hl hz
    refine ⟨r.out,l.ticks+(z.ticks+r.ticks),?_,?_⟩
    · rw [r.exactOut,z.exactOut,l.exactOut,Occ.run]; rfl
    · rw [Nat.succ_mul]
      exact Nat.add_le_add l.within (Nat.add_le_add z.within r.within)

end GraphRegularity.Occ.Word
