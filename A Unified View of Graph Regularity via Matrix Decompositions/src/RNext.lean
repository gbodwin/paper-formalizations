import RMatrix
import RBatch
import OWCalibration
namespace GraphRegularity.Occ.Word
open Machine Machine.WL Cost
variable {n b : ℕ} {A : MatrixQ n} {α : ℚ}

def stepCost (n b U : ℕ) := blockTime n b + RR.inspectCost n (blockWidth n b) U +
  (n*(n*7+n*2+3)+indexCost n)
def nextWidth (n b : ℕ) := RR.scoreWidth n (blockWidth n b)

def nextWord (q : OracleQ n) (U : ℕ) (mode : Bool) (P : Part (Fin n))
    (ha : Sized b A) (hp : Bits b (α:ℝ)) :
    let t := tick (RR.config q U mode A α) P
    Bill (t.next,t.score) (stepCost n b U) := by
  let d := blockWord P ha hp
  have hd : Sized (blockWidth n b) d.out := by rw [d.exactOut]; exact blockBits P ha hp
  let z := RR.inspectWord q U P mode hd
  let a := RefineRun.labels (Equiv.refl (Fin n)) z.out.1
  let v := compact (Equiv.refl (Fin n)) a.1
  have hy : a.2 = n*(n*7+n*2+3) := by rw [RefineRun.labels_cost,Fintype.card_fin]
  have hv : v.2 ≤ indexCost n := by simpa [v] using compact_cost (Equiv.refl (Fin n)) a.1
  refine ⟨(v.1,z.out.2),d.ticks+z.ticks+(a.2+v.2),?_,
    Nat.add_le_add (Nat.add_le_add d.within z.within) (Nat.add_le_add hy.le hv)⟩
  unfold v a
  rw [z.exactOut,d.exactOut,RR.inspect_eq]
  rfl

theorem nextBits (q : OracleQ n) (U : ℕ) (mode : Bool) (P : Part (Fin n))
    (ha : Sized b A) (hp : Bits b (α:ℝ)) :
    Bits (nextWidth n b) ((tick (RR.config q U mode A α) P).score:ℝ) := by
  have h := RR.inspect_bits q U P mode (blockBits P ha hp)
  rw [RR.inspect_eq] at h
  exact h

variable [NeZero n]
theorem scoreBound (q : OracleQ n) (U : ℕ) (mode : Bool)
    (ha : Sized b A) (hp : Bits b (α:ℝ)) (i : ℕ) :
    Bits (nextWidth n b) ((Occ.run (RR.config q U mode A α) i).score:ℝ) := by
  let c := RR.config q U mode A α
  induction i with
  | zero => simp only [Occ.run,Rat.cast_zero]; exact Bits.zero
  | succ i ih =>
    by_cases h : i = 0 ∨ (tick c (Occ.run c i).current).score < (Occ.run c i).score
    · rw [(Occ.replace c i h).2]; exact nextBits q U mode _ ha hp
    · rw [(Occ.retain c i h).2]; exact ih
end GraphRegularity.Occ.Word
