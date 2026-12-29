import BitClean
import RRun

namespace GraphRegularity.Occ.Stack
open GraphRegularity.Machine GraphRegularity.Cost GraphRegularity.Occ.Word

/-- A bound for the complete label transformation with scratch cleanup.
The input consists of two symbol stacks. Cut computation is a separate stage. -/
def bound (n : ℕ) := 20*n^4 + 32*n^3 + 31*n^2 + 29*n + 18

theorem bound_eq (n : ℕ) : time n = bound n := by
  unfold time storage budget Tr.per Tag.total Tag.cost maxTags bound
  ring

variable {n b : ℕ} [NeZero n] {A : MatrixQ n} {α : ℚ}

/-- Both weak and strong branches. Agreement concerns the full partition
indexing. No accuracy or running time assumption on the oracle is used here. -/
theorem wordStep (q : OracleQ n) (U : ℕ) (mode : Bool) (P : Part (Fin n))
    (ha : WL.Sized b A) (hp : Bits b (α:ℝ)) :
    advance^[bound n] (.load (encodePart P) (extra (RR.config q U mode A α) P) []) =
      clean (encodePart (nextWord q U mode P ha hp).out.1) := by
  rw [← bound_eq,WL.Bill.exactOut]
  exact cleanRound _ rfl P

/-- For each actually visited round, the exact input and next partition
are those of the repeated word routine, including their actual label values. -/
theorem inRepeat (q : OracleQ n) (U : ℕ) (mode : Bool)
    (ha : WL.Sized b A) (hp : Bits b (α:ℝ)) (i : ℕ) :
    let P := (repeatWord q U mode ha hp i).out.current
    let Q := (repeatWord q U mode ha hp (i+1)).out.current
    advance^[bound n] (.load (encodePart P) (extra (RR.config q U mode A α) P) []) =
      clean (encodePart Q) := by
  dsimp only
  rw [← bound_eq,WL.Bill.exactOut,WL.Bill.exactOut]
  exact cleanRound (RR.config q U mode A α) rfl _

omit [NeZero n] in
/-- Aggregation over the label calls alone. Between calls the incoming
cut mask stack is supplied separately by the enclosing algorithm. -/
theorem labelBudget (d : ℕ) (hd : d ≤ n) :
    (∑ _ : Fin d, bound n) ≤ 20*n^5 + 32*n^4 + 31*n^3 + 29*n^2 + 18*n := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  apply (Nat.mul_le_mul_right (bound n) hd).trans
  unfold bound
  exact le_of_eq (by ring)
end GraphRegularity.Occ.Stack
