import Directed.FairGuarantee
namespace Directed.Fair
open Code
variable {X : Type}

/-- Cost events are a bit, a rational doubling, a comparison, and an
optional subtraction. Return immediately at an emitted result. -/
def metered : List Bool → Code X → ℕ × Code X
  | [], c => (0,c)
  | _::_, .emit x => (0,.emit x)
  | b::t, .fork q l r =>
    let a := 2*q
    let p := if a ≤ 1 then
        (3,if b then r else .fork a l r)
      else if b then (4,.fork (a-1) l r) else (3,l)
    let s := metered t p.2
    (s.1+p.1,s.2)

theorem meter (t : List Bool) (c : Code X) :
    (metered t c).2 = read t c ∧ (metered t c).1 ≤ 4*spent t c := by
  induction t generalizing c with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons b t ih =>
    cases c with
    | emit x => exact ⟨(stable t x).symm,le_rfl⟩
    | fork q l r =>
      have e := ih ((fork q l r).step b)
      rw [metered,Code.read,Code.spent]
      cases b <;> by_cases h : 2*q ≤ 1 <;>
        simp only [step,h,Bool.false_eq_true,↓reduceIte] at e ⊢ <;>
        exact ⟨e.1,by omega⟩

theorem expected_work {c : Code X} {d : ℕ} (w : Work c d) (b : ℕ) :
    Code.fair b (fun t => ((metered t c).1:ℝ)) ≤ 8*(d:ℝ) := by
  calc
    _ ≤ Code.fair b (fun t => 4*(Code.spent t c:ℝ)) :=
      Code.monotone _ _ _ (fun t _ => by exact_mod_cast (meter t c).2)
    _ ≤ _ := by rw [Code.mul]; linarith only [w.1 b]

/-- Represent a threshold by a numerator on a fixed grid. No division
or denominator growth is needed during the unresolved branch. -/
theorem fixed_grid (a b : ℕ) (h : a ≤ b) (hb : 0 < b) :
    (2*(a:ℚ)/b ≤ 1 ↔ 2*a ≤ b) ∧
    (2*a ≤ b → 2*((a:ℚ)/b) = ((2*a:ℕ):ℚ)/b) ∧
    (b < 2*a → 2*a-b ≤ b ∧ 2*((a:ℚ)/b)-1 = ((2*a-b:ℕ):ℚ)/b) := by
  refine ⟨?_,?_,?_⟩
  · rw [div_le_one (by positivity)]
    norm_cast
  · intro _
    rw [← mul_div_assoc]
    norm_cast
  · intro e
    refine ⟨by omega,?_⟩
    rw [Nat.cast_sub e.le,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
end Directed.Fair
