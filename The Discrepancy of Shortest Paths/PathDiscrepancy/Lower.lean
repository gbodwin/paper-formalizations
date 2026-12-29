import PathDiscrepancy.Layered
import PathDiscrepancy.Upper

/-! Theorem 5.1: the finite quantitative deduction using the cited Larsen bound.
All constants and assumptions are explicit. -/
namespace PathDiscrepancy
open Finset
universe u v
variable {V : Type u} {I : Type v} [DecidableEq V]

/-- Lemma 3.8 [45, Corollary 1] in the regime n ≤ p, weakened using 8e ≤ 24.
After squaring and clearing denominators it says T⁵ ≤ p(24nQd)², with
T=tr(M), Q=tr(M²) and d an absolute discrepancy on a witnessing restriction. -/
def LarsenTrace : Prop :=
  ∀ {X : Type u} {J : Type v} [DecidableEq X]
    (P : Finset J) (S : Finset X) (row : J → Finset X),
    (∀ i ∈ P, row i ⊆ S) → S.card ≤ P.card → 0 < traceOne P S row →
    ∃ Y ⊆ S, ∀ c : X → Bool, ∃ i ∈ P,
      (traceOne P S row)^5 ≤ P.card *
        (24 * (S.card * traceTwo P S row) * (linearAnswer Y (row i) c).natAbs)^2

private theorem cancelTrace (p L T Q d C : ℕ) (pPos : 0 < p) (lPos : 0 < L)
    (trace : T = p*L) (ratio : Q ≤ (C+2)*T^2)
    (bound : T^5 ≤ p * (24 * Q * d)^2) : L ≤ (24 * (C+2) * d)^2 := by
  have tPos : 0 < T := trace.symm ▸ Nat.mul_pos pPos lPos
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pPos (Nat.pow_pos tPos (n := 4)))
  calc
    p * T^4 * L = T^5 := by rw [trace]; ring
    _ ≤ _ := bound
    _ ≤ p * (24 * ((C+2)*T^2) * d)^2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ratio)) _)
    _ = _ := by ring

/-- A fourth-power lower bound with the maximum taken over the given rows.
Duplicate rows never affect it. -/
def lowerWitness (P : Finset I) (S : Finset V) (row : I → Finset V)
    (n B : ℕ) : Prop :=
  ∃ Y ⊆ S, ∀ c : V → Bool, ∃ i ∈ P,
    n ≤ B * (linearAnswer Y (row i) c).natAbs ^ 4

/-- Section 5.1 at explicit integer parameters. For n ≤ (F log(n) L)² and
constant C,F, this is the fourth-power version of Ω(n^(1/4)/√log(n)).
The input is only the layered incidence data, with no discrepancy assumption. -/
theorem layered_five_one (ext : LarsenTrace.{u,v})
    {P : Finset I} {S : Finset V} {row : I → Finset V} {layer : V → ℕ}
    {L D : ℕ} (h : LayeredInput P S row layer L D)
    (k C B : ℕ) (size : L ≤ 2^k) (many : S.card * (k+1) ≤ P.card)
    (degree : S.card * D ≤ C * (P.card * L))
    (scale : S.card ≤ (B*L)^2) (pPos : 0 < P.card) (lPos : 0 < L) :
    lowerWitness P S row S.card (B^2 * (24*(C+2))^4) := by
  have card : S.card ≤ P.card := by rw [Nat.mul_succ] at many; omega
  have pos : 0 < traceOne P S row := by rw [h.trace]; exact Nat.mul_pos pPos lPos
  obtain ⟨Y, sub, hard⟩ := ext P S row h.inside card pos
  refine ⟨Y, sub, fun c => ?_⟩
  obtain ⟨i, hi, lb⟩ := hard c
  refine ⟨i, hi, scale.trans ?_⟩
  have low := cancelTrace _ _ _ _ _ C pPos lPos h.trace (h.ratio k C size many degree) lb
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left B low) 2).trans
  exact le_of_eq (by ring)

/-- Retaining all the hard rows and restricting larger rows to the old ground
set transfers a max-norm witness. This does not assert a normalized ℓ₂ transfer. -/
theorem lowerWitness.extend {J : Type*} {P : Finset I} {S : Finset V}
    {row : I → Finset V} {n B : ℕ} (h : lowerWitness P S row n B)
    (Q : Finset J) (T : Finset V) (other : J → Finset V) (sub : S ⊆ T)
    (preserve : ∀ i ∈ P, ∃ j ∈ Q, S ∩ other j = S ∩ row i) :
    lowerWitness Q T other n B := by
  obtain ⟨Y, hY, hard⟩ := h
  refine ⟨Y, hY.trans sub, fun c => ?_⟩
  obtain ⟨i, hi, lb⟩ := hard c
  obtain ⟨j, hj, eq⟩ := preserve i hi
  refine ⟨j, hj, ?_⟩
  have he : Y ∩ other j = Y ∩ row i := by
    have := congrArg (Y ∩ ·) eq
    simpa only [← inter_assoc, inter_eq_left.mpr hY] using this
  rw [linearAnswer_eq, he, ← linearAnswer_eq]
  exact lb

end PathDiscrepancy
