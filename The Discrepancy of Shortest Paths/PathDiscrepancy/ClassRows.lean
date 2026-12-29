import PathDiscrepancy.Graphs
import PathDiscrepancy.Tables
import PathDiscrepancy.Maximum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Appendix C. Finite all-pairs incidence matrices and the actual hereditary
discrepancy, minimized separately on each subset of columns. -/
namespace PathDiscrepancy.Extrema
open Finset Ordered
universe u
variable {V : Type u} [DecidableEq V] [Fintype V]
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Matrix (V : Type*) := V × V → Finset V
abbrev Class (V : Type*) := (V → V → Prop) → Prop

def bounded (M : Matrix V) (d : ℕ) : Prop :=
  ∀ Y : Finset V, ∃ c : V → Bool, ∀ i, (linearAnswer Y (M i) c).natAbs ≤ d

theorem finite_bound (M : Matrix V) : ∃ d, bounded M d := by
  refine ⟨Fintype.card V,fun Y => ⟨fun _ => true,fun i => ?_⟩⟩
  rw [linearAnswer_eq]
  simpa [sign] using card_le_univ (Y ∩ M i)

noncomputable def herdisc (M : Matrix V) : ℕ := by
  classical
  exact Nat.find (finite_bound M)

theorem attained (M : Matrix V) : bounded M (herdisc M) := by
  classical
  exact Nat.find_spec (finite_bound M)

theorem lower {M : Matrix V} {n D : ℕ} (hard : lowerWitness univ univ M n D) :
    n ≤ D * herdisc M ^ 4 := by
  obtain ⟨Y,_,h⟩ := hard
  obtain ⟨c,hc⟩ := attained M Y
  obtain ⟨i,_,le⟩ := h c
  exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hc i) _))

theorem squared {M : Matrix V} {B : ℕ}
    (h : ∀ Y : Finset V, ∃ c : V → Bool, ∀ i, (linearAnswer Y (M i) c).natAbs^2 ≤ B) :
    herdisc M ^ 2 ≤ B := by
  classical
  by_contra! lt
  have pos : 0 < herdisc M := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at lt
    simp at lt
  have small : bounded M (herdisc M - 1) := by
    intro Y
    obtain ⟨c,hc⟩ := h Y
    refine ⟨c,fun i => Nat.le_sub_one_of_lt ?_⟩
    by_contra! bad
    exact (lt.trans_le (Nat.pow_le_pow_left bad 2)).not_ge (hc i)
  have le : herdisc M ≤ herdisc M - 1 := Nat.find_min' (finite_bound M) small
  omega

def realized (R : Type*) [Field R] [LinearOrder R] (F : Class V) (M : Matrix V) :=
  ∃ (a : V → V → Prop) (w : V → V → R) (T : V → V → List V),
    F a ∧ (∀ x y, a x y → a y x) ∧ (∀ x y, w x y = w y x) ∧
    (∀ x y, Geodesic a w (T x y)) ∧
    (∀ x y, (T x y).head? = some x ∧ (T x y).getLast? = some y) ∧
    M = fun e => (T e.1 e.2).toFinset

theorem realized.upper {F : Class V} {M : Matrix V} (h : realized R F M)
    (tail : SignTail.{u}) {k r : ℕ} (pos : 0 < k) (size : Fintype.card V ≤ k*k)
    (enough : 2*(Fintype.card V)^2 < 2^r) : herdisc M ^ 2 ≤ 4*k*r := by
  obtain ⟨a,w,T,_,sym,ws,geo,_,rfl⟩ := h
  let P := (univ : Finset (V × V)).image (fun e => T e.1 e.2)
  have paths : ∀ p ∈ P, Geodesic a w p := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact geo _ _
  have cap : P.card ≤ (Fintype.card V)^2 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_prod,pow_two]
  have bound := (undirected_graph tail sym ws paths univ (fun _ _ => subset_univ _)
    k r pos (by simpa using size) ((Nat.mul_le_mul_left _ cap).trans_lt enough)).1
  apply squared
  intro Y
  obtain ⟨c,hc⟩ := bound Y (subset_univ _)
  exact ⟨c,fun e => hc _ (mem_image_of_mem _ (mem_univ e))⟩

end PathDiscrepancy.Extrema
