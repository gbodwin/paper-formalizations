import PathDiscrepancy.LineRestriction
import Mathlib.Tactic.LinearCombination

/-! Actual affine lines. Left summands are vertical. Right summands
are slope and intercept, so each geometric line has one representation. -/
namespace PathDiscrepancy.PointLine
open Finset
variable {R : Type*} [Field R]

abbrev Line (R : Type*) := R ⊕ R × R

def onLine (p : R × R) : Line R → Prop
  | .inl a => p.1 = a
  | .inr l => p.2 = l.1 * p.1 + l.2

theorem two_points {p q : R × R} {l j : Line R} (ne : p ≠ q)
    (pl : onLine p l) (ql : onLine q l) (pj : onLine p j) (qj : onLine q j) : l = j := by
  have diff (m b : R) (hp : p.2 = m*p.1+b) (hq : q.2 = m*q.1+b) : p.1 ≠ q.1 := by
    intro eq
    exact ne (Prod.ext eq (by rw [hp,hq,eq]))
  rcases l with a|⟨a,b⟩ <;> rcases j with c|⟨c,d⟩ <;>
    simp only [onLine] at pl ql pj qj
  · rw [← pl,← pj]
  · exact (diff c d pj qj (pl.trans ql.symm)).elim
  · exact (diff a b pl ql (pj.trans qj.symm)).elim
  have e : a = c := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (diff a b pl ql))
    rw [mul_sub,mul_sub]
    linear_combination pj - pl + ql - qj
  subst c
  have f : b = d := add_left_cancel (pl.symm.trans pj)
  rw [f]

noncomputable def points (S : Finset (R × R)) (l : Line R) : Finset (R × R) := by
  classical
  exact S.filter fun p => onLine p l

noncomputable def through (P : Finset (Line R)) (p q : R × R) : Finset (Line R) := by
  classical
  exact P.filter fun l => onLine p l ∧ onLine q l

variable [DecidableEq R] {S : Finset (R × R)} {P : Finset (Line R)}

theorem multiplicity {p q : R × R} (hp : p ∈ S) (hq : q ∈ S) :
    gram P (bitMatrix (points S)) p q = (through P p q).card := by
  classical
  rw [show (through P p q).card = ∑ _l ∈ through P p q, (1:ℕ) by simp]
  unfold gram through
  rw [sum_filter]
  exact sum_congr rfl fun l _ => by
    by_cases x : onLine p l <;> by_cases y : onLine q l <;>
      simp [points,bitMatrix,x,y,hp,hq]

omit [DecidableEq R] in
theorem pair_count {p q : R × R} (ne : p ≠ q) :
    (through P p q).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,a,b⟩ := mem_filter.mp hi
  obtain ⟨_,c,d⟩ := mem_filter.mp hj
  exact two_points ne a b c d

theorem regular_lines {d C : ℕ} (equal : P.card = S.card) (size : P.card ≤ C*d^3)
    (lengths : ∀ i ∈ P, d ≤ (points S i).card ∧ (points S i).card ≤ C*d)
    (degree : ∀ x ∈ S, (through P x x).card ≤ C*d) :
    Regular P S (points S) d C := by
  classical
  refine ⟨equal,size,fun _ _ => filter_subset _ _,lengths,?_,?_⟩
  · intro x hx
    rw [multiplicity hx hx]
    exact degree x hx
  intro x hx y hy ne
  rw [multiplicity hx hy]
  exact pair_count ne

end PathDiscrepancy.PointLine
