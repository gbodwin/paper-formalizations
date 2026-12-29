import LocalError.Completion
import LocalError.PlusFour
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace LocalError.Network
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {ε : ℝ}

theorem plusSix (N : Network V) (P : Finset (V × V)) (d R : ℕ)
    (he : 0 ≤ ε) (hR : 8 ≤ R*ε) (hd : 0 < d) (h : P.card ≤ d^4) :
    ∃ J, N.Spans P J (6+ε) ∧
      J.card ≤ (3+72*(R+1))*Fintype.card V*d := by
  let n := Fintype.card V
  let m := n/d^3
  let M := d^2*(m+1)
  obtain ⟨J,hJ,hc⟩ := N.sixBudget P d m he hR
  have h0 : n ≤ d^3*(m+1) := (Nat.lt_mul_div_succ n (by positivity : 0 < d^3)).le
  have h1 : P.card*(2*m) ≤ 2*n*d := by
    calc
      _ ≤ d^4*(2*m) := Nat.mul_le_mul_right _ h
      _ = 2*(d^3*m)*d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le n _))
  have h2 : 72*(n*(n*(R+1))) ≤ M*(72*(R+1)*n*d) := by
    calc
      _ ≤ 72*(n*(d^3*(m+1)*(R+1))) := by gcongr
      _ = _ := by unfold M; ring
  refine ⟨J,hJ,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M by unfold M; positivity)
  apply hc.trans
  calc
    _ ≤ M*(n*d+2*n*d) + M*(72*(R+1)*n*d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) h2
    _ = _ := by unfold M n; ring

/-- Theorem 1.2, integer fourth-power version, with all ε costs explicit. -/
theorem theorem12 (N : Network V) (P : Finset (V × V)) (he : 0 < ε) :
    ∃ J, N.Spans P J (6+ε) ∧
      J.card^4 ≤ (2*(3+72*(⌈8/ε⌉₊+1)))^4 * (Fintype.card V)^4 * P.card := by
  by_cases hz : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  obtain ⟨d,hd,hp,hu⟩ := rounding P.card 4 (by decide) (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  let R := ⌈8/ε⌉₊
  have hR : 8 ≤ (R : ℝ)*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  obtain ⟨J,hJ,hc⟩ := N.plusSix P d R he.le hR hd hp
  refine ⟨J,hJ,(Nat.pow_le_pow_left hc 4).trans ?_⟩
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hu).trans
  exact le_of_eq (by unfold R; ring)

end LocalError.Network
