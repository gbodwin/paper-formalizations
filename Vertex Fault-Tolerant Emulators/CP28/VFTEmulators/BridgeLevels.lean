import VFTEmulators.CheckpointSixteen
namespace VFTEmulators.FilterFan
open Finset
open scoped ENNReal
noncomputable section
inductive Side where
  | start | pillar | active | inactive | row | col | finish
open Side
def base : Side → ℕ
  | .start | .pillar => 1
  | .active | .inactive => 0
  | .row => 4
  | .col => 3
  | .finish => 2
def lift : Side → ℕ
  | .start => 0
  | .pillar | .active => 1
  | .inactive => 2
  | .row | .col => 5
  | .finish => 6
def physical : Side → Side → Bool
  | .start, .pillar | .start, .active | .start, .inactive | .start, .finish
  | .pillar, .active | .pillar, .inactive | .row, .col | .col, .finish => true
  | _, _ => false
def allowed : Side → Side → Bool
  | .start, .pillar | .start, .active | .pillar, .active | .pillar, .inactive
  | .active, .inactive | .row, .col | .col, .finish | .row, .finish
  | .inactive, .row | .active, .row | .inactive, .col => true
  | _, _ => false
theorem base_ok : ∀ a b, (physical a b || physical b a) = true → base b ≤ base a + 1 := by intro a b; cases a <;> cases b <;> decide
theorem lift_ok : ∀ a b, (allowed a b || allowed b a) = true →
    lift b ≤ lift a + 1 ∨ (base a = 0 ∧ lift b ≤ lift a + base b) := by intro a b; cases a <;> cases b <;> decide

variable {V : Type} {G H : Graph V} {w : Weight V} {u v x y : V} {F : Finset V}
theorem positive (low : ∀ a b, Adj G a b → 1 ≤ w a b) (ne : x ≠ y) :
    1 ≤ dist G w F x y := by
  apply le_dist
  intro c p
  cases p with
  | nil => exact (ne rfl).elim
  | cons _ e _ => exact (low _ _ e).trans le_self_add

theorem barrier (kind : V → Side) (hu : kind u = start) (hv : kind v = finish)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b)
    (input : ∀ a b, a ∉ F → b ∉ F → Adj G a b →
      (physical (kind a) (kind b) || physical (kind b) (kind a)) = true)
    (out : ∀ a b, a ∉ F → b ∉ F → Adj H a b →
      (allowed (kind a) (kind b) || allowed (kind b) (kind a)) = true) :
    (6 : ℝ≥0∞) ≤ cost G H w F u v := by
  have lips (a b : V) (ha : a ∉ F) (hb : b ∉ F) (e : Adj G a b) :
      (base (kind b) : ℝ≥0∞) ≤ base (kind a) + w a b := by
    apply le_trans _ (add_le_add le_rfl (low _ _ e))
    exact_mod_cast base_ok _ _ (input _ _ ha hb e)
  have L (a b : V) (ha : a ∉ F) (hb : b ∉ F) (e : Adj H a b) :
      (lift (kind b) : ℝ≥0∞) ≤ lift (kind a) + dist G w F a b := by
    rcases lift_ok _ _ (out _ _ ha hb e) with h|⟨z,n⟩
    · apply le_trans _ (add_le_add le_rfl (positive low e.1))
      exact_mod_cast h
    have d := Online.potential G w F (base ∘ kind) lips (x := a) (y := b) z
    apply le_trans _ (add_le_add le_rfl d)
    simp only [Function.comp_apply]
    exact_mod_cast n
  simpa [hv,lift] using Online.potential H (dist G w F) F (lift ∘ kind) L
    (x := u) (y := v) (by simp [hu,lift])
end
end VFTEmulators.FilterFan
