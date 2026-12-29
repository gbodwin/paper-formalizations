import Spanning.Deadline
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Spanning.Sampling.Lottery
open Finset
variable {A : Type} (a : Lottery A)

def average (m : ℕ) (f : (Fin m → A) → ℚ) :=
  (∑ w ∈ tapes a.edges m, f w) / (tapes a.edges m).card

theorem empty_average (f : (Fin 0 → A) → ℚ) :
    a.average 0 f = f Fin.elim0 := by
  classical
  have eq : tapes a.edges 0 = {Fin.elim0} := by
    ext x
    have h : x = (Fin.elim0 : Fin 0 → A) := Subsingleton.elim _ _
    exact iff_of_true (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i)
      (mem_singleton.mpr h)
  simp [average,eq]

def push {m : ℕ} (x : A) (w : Fin m → A) : Fin (m+1) → A :=
  Fin.cons x w

theorem in_tape {E : Finset A} {m : ℕ} {x : A} {w : Fin m → A} :
    push x w ∈ tapes E (m+1) ↔ x ∈ E ∧ w ∈ tapes E m := by
  simp only [tapes,Fintype.mem_piFinset,Fin.forall_fin_succ,push,Fin.cons_zero,Fin.cons_succ]

theorem tape_sum (m : ℕ) (f : (Fin (m+1) → A) → ℚ) :
    ∑ w ∈ tapes a.edges (m+1), f w =
      ∑ x ∈ a.edges, ∑ w ∈ tapes a.edges m, f (push x w) := by
  rw [← sum_product']
  symm
  apply sum_equiv (Fin.consEquiv fun _ : Fin (m+1) => A)
  · intro x
    rw [mem_product]
    exact in_tape.symm
  · intro x _
    rfl

theorem split_average (m : ℕ) (f : (Fin (m+1) → A) → ℚ) :
    a.average (m+1) f = a.avg (fun x => a.average m (fun w => f (push x w))) := by
  unfold average avg
  rw [a.tape_sum,sum_rat_div]
  simp only [tapes_card,pow_succ,Nat.cast_mul,div_eq_mul_inv,mul_inv,mul_assoc]

end Spanning.Sampling.Lottery
