import PolynomialVFT.Design
import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

open Polynomial
variable {K : Type} [Field K] {d : ℕ}

/-- Polynomial formed from chunks in increasing degree order. -/
def message (x : Fin d → K) : K[X] := ∑ j, monomial j.val (x j)

theorem chunk (x : Fin d → K) (j : Fin d) : (message x).coeff j.val = x j := by
  simp [message,finsetSum_coeff,coeff_monomial,Fin.val_inj]

theorem distinct : Function.Injective (message (K := K) (d := d)) := by
  intro x y h
  funext i
  rw [← chunk x i,h,chunk]

theorem degree_bound (x : Fin d → K) : (message x).natDegree ≤ d := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans i.isLt.le

variable [Fintype K]
theorem collisions (x y : Fin d → K) (hne : x ≠ y) :
    count (fun a => (message x).eval a = (message y).eval a) ≤ d := by
  have hn : message x - message y ≠ 0 := sub_ne_zero.mpr (distinct.ne hne)
  apply le_trans _ ((natDegree_sub_le _ _).trans (max_le (degree_bound x) (degree_bound y)))
  apply card_le_degree_of_subset_roots
  intro a ha
  exact (mem_roots hn).mpr (by
    rw [IsRoot.def,eval_sub,sub_eq_zero]
    exact (mem_filter.mp ha).2)

def chunkHash (code : V ↪ (Fin d → K)) (a : K) (x : V) := (message (code x)).eval a

omit [DecidableEq V] in
theorem sparse_chunk (code : V ↪ (Fin d → K)) (f : ℕ) (hp : 4*f*d ≤ Fintype.card K) :
    Sparse (chunkHash code) f := fun _ _ h =>
  (Nat.mul_le_mul_left _ (collisions _ _ (code.injective.ne h))).trans hp

variable [Fintype V]

omit [DecidableEq V] in
def encode (K : Type) [Fintype K] (d : ℕ) (h : Fintype.card V ≤ Fintype.card K ^ d) :
    V ↪ (Fin d → K) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun]))

theorem polynomial_regime (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (k f D : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (hd : 1 ≤ D) (hpoly : Fintype.card V ≤ f^D) :
    ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩; ∃ (code : V ↪ (Fin D → ZMod p)),
      4*f*D < p ∧ p ≤ 8*D*f ∧
      ∃ h : ZMod p → V → ZMod p,
        Sparse h f ∧ (∀ a x, h a x = (message (code x)).eval a) ∧
        Result G (output G w (fast (sets h f) (2*k-1) (10*(2+2*(2*D))))) w k f
          (2*(160*(2*D)^2*(10*(2+2*(2*D))))*20^2) := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*f*D) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have he : Fintype.card V ≤ Fintype.card (ZMod p)^D := by
    rw [ZMod.card]
    exact hpoly.trans (Nat.pow_le_pow_left (by nlinarith) _)
  let code := encode (ZMod p) D he
  have hc := sparse_chunk code f (by rw [ZMod.card]; omega)
  refine ⟨p,hp,code,hlo,by nlinarith,chunkHash code,hc,fun _ _ => rfl,?_⟩
  exact deterministic G w hw k f (2*D) hk hf hn _ hc (by rw [ZMod.card]; nlinarith)

end PolynomialVFT
