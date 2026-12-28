import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace BH.Source
open Finset

/-- P2 in the integer row labels before adding the common layer offset.
M rows per layer, C the largest allowed increment, zero-based layers. -/
theorem proposition2 {M C L s i : ℕ} (hs : 1 ≤ s) (hs' : 2*s ≤ M)
    (fit : 4*L*C ≤ M) (hi : i+1 < L) (x : ℕ → ℕ)
    (hx : ∀ j < i, x j ≤ C) :
    {a : ℕ | a ≤ C ∧ 1 ≤ s+(∑ j ∈ range i, x j)+a ∧ s+(∑ j ∈ range i, x j)+a ≤ M}
      = {a | a ≤ C} := by
  have hsum : ∑ j ∈ range i, x j ≤ i*C := by
    apply (sum_le_sum (s:=range i) (fun j hj => hx j (mem_range.mp hj))).trans
    simp
  ext a
  refine ⟨fun h => h.1,fun ha => ⟨ha,by omega,?_⟩⟩
  change a ≤ C at ha
  linarith [Nat.mul_le_mul_right C hi.le]

theorem translate_disjoint {A : Type} [AddRightCancelSemigroup A]
    (p q step : ℕ → A) (m n : ℕ) (hne : p 0 ≠ q 0)
    (hp : ∀ i, i+1 < m → p (i+1) = p i + step i)
    (hq : ∀ i, i+1 < n → q (i+1) = q i + step i) :
    Disjoint {u : ℕ × A | u.1 < m ∧ u.2 = p u.1}
      {u : ℕ × A | u.1 < n ∧ u.2 = q u.1} := by
  have h (i : ℕ) (hm : i < m) (hn : i < n) : p i ≠ q i := by
    induction i with
    | zero => exact hne
    | succ i ih =>
      rw [hp i hm,hq i hn]
      exact fun e => ih (by omega) (by omega) (add_right_cancel e)
  exact Set.disjoint_left.mpr fun u a b => h _ a.1 b.1 (a.2.symm.trans b.2)

/-- P4. One integer coordinate after subtracting the common shifts. -/
theorem proposition4 (p q step : ℕ → ℤ) (m : ℕ) (hne : p 0 ≠ q 0)
    (hp : ∀ i, i+1 < m → p (i+1) = p i + step i)
    (hq : ∀ i, i+1 < m → q (i+1) = q i + step i) :
    Disjoint {u : ℕ × ℤ | u.1 < m ∧ u.2 = p u.1}
      {u : ℕ × ℤ | u.1 < m ∧ u.2 = q u.1} := translate_disjoint p q step m m hne hp hq

/-- P8. Both spatial coordinates, even for different stopping layers. -/
theorem proposition8 (p q step : ℕ → ℤ × ℤ) (m n : ℕ) (hne : p 0 ≠ q 0)
    (hp : ∀ i, i+1 < m → p (i+1) = p i + step i)
    (hq : ∀ i, i+1 < n → q (i+1) = q i + step i) :
    Disjoint {u : ℕ × (ℤ × ℤ) | u.1 < m ∧ u.2 = p u.1}
      {u : ℕ × (ℤ × ℤ) | u.1 < n ∧ u.2 = q u.1} := translate_disjoint p q step m n hne hp hq

/-- The deterministic last step of L5/L12, after the overlap event.
In L5 use the integer index q times the slope, in L12 the direction index. -/
theorem incidence {J : Type} (I : Finset J) (idx : J → ℕ)
    (inj : Set.InjOn idx I) (z n q : ℕ) (hz : 0 < z)
    (overlap : ∀ a ∈ I, ∀ b ∈ I, idx a < idx b →
      (z:ℝ) * ((idx b:ℝ) - idx a) ≤ 8*q*Real.log n) :
    (I.card:ℝ) ≤ max (16*q*Real.log n / z) 1 := by
  by_cases h : I.card ≤ 1
  · exact le_trans (by exact_mod_cast h) (le_max_right _ _)
  have ne := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨a,ha,hmin⟩ := I.exists_min_image idx ne
  obtain ⟨b,hb,hmax⟩ := I.exists_max_image idx ne
  have hc : I.card ≤ (Icc (idx a) (idx b)).card :=
    card_le_card_of_injOn idx (fun j hj => mem_Icc.mpr ⟨hmin j hj,hmax j hj⟩) inj
  rw [Nat.card_Icc] at hc
  have ho := overlap a ha b hb (by omega)
  have hw : (I.card:ℝ)+2*idx a ≤ 2*idx b := by
    exact_mod_cast (show I.card+2*idx a ≤ 2*idx b by omega)
  apply le_trans _ (le_max_left _ _)
  apply (le_div_iff₀ (by exact_mod_cast hz : (0:ℝ)<z)).mpr
  linarith only [ho,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg z)]

end BH.Source
#print axioms BH.Source.proposition2
#print axioms BH.Source.proposition4
#print axioms BH.Source.proposition8
#print axioms BH.Source.incidence
