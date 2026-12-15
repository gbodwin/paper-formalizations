import OnlineReachabilityPreservers.MaplePairs

/-! Explicit reuse limits for the original-average problem at half six and full eight. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

theorem nine : 61 ≤ 96*rate 8 20 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 8) (b := 96) (a := 5) (d := 20) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

theorem thirteen : 61 ≤ 96*rate 12 120 := by
  simpa only [Nat.cast_ofNat] using
    (propagate (q := 12) (b := 96) (a := 5) (d := 120) (by decide) (by decide) (by decide)
      (by norm_num [rate_succ,rate_zero]))

def SparseBound (F : Finset (Finset V)) (M D j C t : ℕ) : Prop :=
  ∀ P ⊆ F, Sparse P D j C → 6*P.card ≤ 5*M*t

def PairBound (F : Finset (Finset V)) (M D q b t : ℕ) : Prop :=
  ∃ f g, Nominated F f g q b ∧ ∀ P ⊆ F, (∀ v, (Larch.star P v).card ≤ D) →
    Separate P f g → 6*P.card ≤ 5*M*t

def Six (F : Finset (Finset V)) (M : ℕ) : Prop :=
  SparseBound F M 1920 9 99 1 ∨ PairBound F M 1920 8 20 1

def Eight (F : Finset (Finset V)) (M : ℕ) : Prop :=
  SparseBound F M 11520 13 243 4 ∨ PairBound F M 11520 12 30 4

theorem half_limit {M : ℕ} (width : ∀ e ∈ F, e.card = 12) (test : Six F M) : Limited F M 8 20 := by
  rcases test with small|⟨f,g,pick,small⟩
  · refine of_sparse (m := 12) (b := 20) (C := 99)
      (fun e h => by rw [width e h]; decide) (by decide) (by decide) (by decide) ?_
    intro P sub bound
    have := small P sub bound
    omega
  refine of_pairs (fun e h => (width e h).le.trans (by decide)) pick ?_
  intro P sub bound ok
  have := small P sub bound ok
  omega

theorem full_limit {M : ℕ} (width : ∀ e ∈ F, 14 ≤ e.card ∧ e.card ≤ 16)
    (test : Eight F M) : Limited F M 12 120 := by
  rcases test with small|⟨f,g,pick,small⟩
  · refine of_sparse (m := 16) (b := 30) (C := 243) (fun e h =>
      ⟨(by decide : 12 < 14).trans_le (width e h).1,(width e h).2⟩)
      (by decide) (by decide) (by decide) ?_
    intro P sub bound
    have := small P sub bound
    omega
  refine of_pairs (fun e h => (width e h).2.trans (by decide)) pick ?_
  intro P sub bound ok
  have := small P sub bound ok
  omega

end OnlineReachabilityPreservers.Maple
