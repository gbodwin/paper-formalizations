import Spanning.KExecute

namespace Spanning.CertRead
open Random
variable {A : Type} {L t d : ℕ} {p : Op L A}

theorem average_first (f : BlockTape L (d+1) → ℚ) :
    average f = average (fun x : CertRead.Block L =>
      average (fun a : BlockTape L d => f (Fin.cons x a))) := by
  let e := Fin.consEquiv (n := d) (fun _ => CertRead.Block L)
  exact (average_equiv e f).symm.trans (average_pair _)

def invalid (P : A → Prop) [DecidablePred P] : Option A → ℚ
  | none => 1
  | some x => if P x then 1 else 0

theorem execute_mean (P : A → Prop) [DecidablePred P] (h : FitsTime L A p t)
    (depth : t < coinCost L * (d+1)) :
    average (fun z : BlockTape L d => invalid P (p.execute z).val) = p.loss P := by
  induction h generalizing d with
  | finish x k =>
    simp only [Op.execute,invalid,average_const,Op.loss]
  | fail =>
    simp only [Op.execute,invalid,average_const,Op.loss]
  | pay _ ih =>
    simp only [Op.execute,spend,Op.loss]
    exact ih (by omega)
  | flip _ ih =>
    cases d with
    | zero =>
      rw [Nat.mul_one] at depth
      omega
    | succ d =>
      rw [Nat.mul_succ] at depth
      rw [average_first,Op.loss]
      apply average_congr
      intro x
      simp only [Op.execute,Fin.cons_zero,Fin.cons_succ,spend]
      exact ih x (by omega)
  | weaken _ le ih => exact ih (le.trans_lt depth)

theorem fits_blocks (lp : 0 < L) (t : ℕ) : t < coinCost L * (t/coinCost L + 1) := by
  have a : 0 < coinCost L := by
    unfold coinCost Memory.Single.depth
    positivity
  rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul a]
  exact Nat.lt_succ_self _

end Spanning.CertRead
