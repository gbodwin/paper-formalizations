import PathDiscrepancy.Coins

/-! External input. Matoušek [51], §4.6, Proposition 4.16, in a discrete
form for finitely many groups of ordinary subsets. See REVIEW.md for
the change of variables and the absolute constant B. -/
namespace PathDiscrepancy.Entropy
open Finset
universe u

def weight (H s j : ℕ) := 2^(H-((s-j)+(j-s)))

def Rule (B : ℕ) : Prop :=
  ∀ {X : Type u} [DecidableEq X] (A : Finset X) (H s : ℕ), s ≤ H →
    ∀ F : ℕ → Finset (Finset X),
      (∀ j ≤ H, ∀ S ∈ F j, S ⊆ A ∧ S.card ≤ 64 * 16^j) →
      B * (∑ j ∈ range (H+1), (F j).card * 256^j * weight H s j) ≤
        A.card * 256^s * 2^H →
      ∃ D ⊆ A, 10 * (A \ D).card ≤ 9*A.card ∧
        ∃ c : X → Bool, ∀ j ≤ H, ∀ S ∈ F j,
          2^H * (linearAnswer D S c).natAbs ≤ 4^s * weight H s j

variable {H s : ℕ}

theorem budget (small : s ≤ H) :
    ∑ j ∈ range (H+1), weight H s j ≤ 3*2^H := by
  have left (h : ℕ) (b : h ≤ s) :
      ∑ j ∈ range (h+1), weight H s j ≤ 2 * weight H s h := by
    induction h with
    | zero => simp; omega
    | succ h ih =>
      have a := ih (by omega)
      have e : weight H s (h+1) = 2 * weight H s h := by
        unfold weight
        rw [show H-(s-(h+1)+(h+1-s)) = H-(s-h+(h-s))+1 by omega,pow_succ']
      rw [sum_range_succ]
      omega
  have right (h : ℕ) (lo : s ≤ h) (hi : h ≤ H) :
      (∑ j ∈ range (h+1), weight H s j) + weight H s h ≤ 3*2^H := by
    induction h,lo using Nat.le_induction with
    | base =>
      have a := left s le_rfl
      have e : weight H s s = 2^H := by simp [weight]
      omega
    | succ h lo ih =>
      have a := ih (by omega)
      have e : weight H s h = 2 * weight H s (h+1) := by
        unfold weight
        rw [show H-(s-h+(h-s)) = H-(s-(h+1)+(h+1-s))+1 by omega,pow_succ']
      rw [sum_range_succ]
      omega
  exact (Nat.le_add_right _ _).trans (right H small le_rfl)

end PathDiscrepancy.Entropy
