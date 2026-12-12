import LightEFTSpanners.CorrectedPaidPerceptron

/-! Charge each actual pass and the table materialization between
passes. The width invariant includes every solver matrix reached,
even when the original constraints are infeasible. -/
namespace LightEFTSpanners.StrictLP.Meter
open Pack
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty J] [DecidableEq I]

def changeSlots (d l m : ℕ) := 16+(m+1)*(l+1)*(32+16*(d+1))
def passSlots (d r l m : ℕ) := stepSlots d r l m (8*d*d) + changeSlots d l m
def loopSlots (d r l m R : ℕ) := 1+R*passSlots d r l m

def run (is : List I) (js : List J) : ℕ → (J → I → ℤ) → Bool × ℕ :=
  Nat.rec (fun _ => (false,1)) (fun _ recCall a =>
    let s := step is js a (gridSize I)
    match s.1 with
    | none => (true,s.2)
    | some b =>
      let y := recCall (cacheRows is js fun j => alter (gridSize I) b (a j))
      (y.1,s.2 + changeSlots (Fintype.card I) is.length js.length + y.2))

def Safe (C : ℕ) : ℕ → (J → I → ℤ) → Prop :=
  Nat.rec (fun a => Sized a C) (fun _ next a =>
    Sized a C ∧ ∀ b, solveStep a (gridSize I) = some b →
      next (fun j => alter (gridSize I) b (a j)))

omit [DecidableEq I] in
theorem safe {a : J → I → ℤ} {B R C : ℕ} (ha : Sized a B)
    (h : B + R * multiplier (Fintype.card I) (gridSize I) ≤ C) : Safe C R a := by
  have hb : Sized a C := fun j i =>
    (ha j i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  induction R generalizing B a with
  | zero => exact hb
  | succ r ih =>
    refine ⟨hb,fun b he => ?_⟩
    have hg := alter_bits ha (step_bound he)
    rw [Nat.succ_mul] at h
    exact ih hg (by omega) (fun j i => (hg j i).trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem run_succ (is : List I) (js : List J) (R : ℕ) (a : J → I → ℤ) :
    run is js (R+1) a =
    match solveStep a (gridSize I) with
    | none => (true,(step is js a (gridSize I)).2)
    | some b =>
      let y := run is js R (fun j => alter (gridSize I) b (a j))
      (y.1,(step is js a (gridSize I)).2 + changeSlots (Fintype.card I) is.length js.length + y.2) := by
  simp only [run,(step_spec is js a (gridSize I)).1,cacheRows_eq]

theorem run_spec (is : List I) (js : List J) (R : ℕ) (a : J → I → ℤ) :
    (run is js R a).1 = loop is js R a ∧
    (run is js R a).2 ≤ loopSlots (Fintype.card I) (Fintype.card J) is.length js.length R := by
  induction R generalizing a with
  | zero => exact ⟨rfl,by simp [run,loopSlots]⟩
  | succ r ih =>
    rw [run_succ,loop_succ,loopSlots,Nat.succ_mul,← add_assoc,add_comm (1+_)]
    have hp := (step_spec is js a (gridSize I)).2
    cases h : solveStep a (gridSize I) with
    | none => exact ⟨rfl,(hp.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)⟩
    | some b =>
      obtain ⟨he,hb⟩ := ih (fun j => alter (gridSize I) b (a j))
      exact ⟨he,Nat.add_le_add (Nat.add_le_add_right hp _) hb⟩

def initSlots (l m : ℕ) := 16 + (l+1)*(m+1)*(16+8*(m+1))
def testSlots (d r l R : ℕ) := initSlots l r + loopSlots d r l r R

def check (is : List I) (t : I) (A D : ℕ) (rs : List (I → ℤ)) :=
  let js := List.finRange (rs.length+1)
  let R := limit (Fintype.card I) (exponent I A D)
  let y := run is js R (cacheRows is js (system t D rs))
  (y.1,initSlots is.length (rs.length+1) + y.2)

theorem check_spec (is : List I) (t : I) (A D : ℕ) (rs : List (I → ℤ)) :
    (check is t A D rs).1 = test is t A D rs ∧
    (check is t A D rs).2 ≤ testSlots (Fintype.card I) (rs.length+1) is.length
      (limit (Fintype.card I) (exponent I A D)) := by
  let js := List.finRange (rs.length+1)
  obtain ⟨he,hb⟩ := run_spec is js (limit (Fintype.card I) (exponent I A D))
    (cacheRows is js (system t D rs))
  rw [Fintype.card_fin,show js.length = rs.length+1 by simp [js]] at hb
  exact ⟨he,Nat.add_le_add_left hb _⟩

end LightEFTSpanners.StrictLP.Meter
