import VFTEmulators.SelectedPaths
namespace VFTEmulators.FilterFan
open Finset Side
open scoped ENNReal
noncomputable section
variable {V : Type} {G H : Graph V} {w : Weight V} {u v : V} {F : Finset V}
theorem full_barrier (kind : V → Side) (hu : kind u = start) (hv : kind v = finish)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b)
    (input : ∀ a b, a ∉ F → b ∉ F → Adj G a b →
      (physical (kind a) (kind b) || physical (kind b) (kind a)) = true)
    (out : ∀ a b, a ∉ F → b ∉ F → Adj H a b →
      kind a = kind b ∨ (allowed (kind a) (kind b) || allowed (kind b) (kind a)) = true) :
    (6 : ℝ≥0∞) ≤ cost G H w F u v := by
  have lips (a b : V) (ha : a ∉ F) (hb : b ∉ F) (e : Adj G a b) :
      (base (kind b) : ℝ≥0∞) ≤ base (kind a) + w a b := by
    apply le_trans _ (add_le_add le_rfl (low _ _ e))
    exact_mod_cast base_ok _ _ (input _ _ ha hb e)
  have L (a b : V) (ha : a ∉ F) (hb : b ∉ F) (e : Adj H a b) :
      (lift (kind b) : ℝ≥0∞) ≤ lift (kind a) + dist G w F a b := by
    rcases out _ _ ha hb e with eq|diff
    · rw [eq];exact le_self_add
    rcases lift_ok _ _ diff with h|⟨z,n⟩
    · apply le_trans _ (add_le_add le_rfl (positive low e.1))
      exact_mod_cast h
    have d := Online.potential G w F (base ∘ kind) lips (x := a) (y := b) z
    apply le_trans _ (add_le_add le_rfl d)
    simp only [Function.comp_apply]
    exact_mod_cast n
  simpa [hv,lift] using Online.potential H (dist G w F) F (lift ∘ kind) L
    (x := u) (y := v) (by simp [hu,lift])
theorem whole_test (kind : V → Side) (hu : kind u = .start) (hv : kind v = .finish)
    (low : ∀ a b, Adj G a b → 1 ≤ w a b)
    (input : ∀ a b, a ∉ F → b ∉ F → Adj G a b →
      (physical (kind a) (kind b) || physical (kind b) (kind a)) = true)
    (out : ∀ a b, a ∉ F → b ∉ F → Adj H a b →
      kind a = kind b ∨ (allowed (kind a) (kind b) || allowed (kind b) (kind a)) = true)
    (sz : F.card ≤ 3) (nu : u ∉ F) (nv : v ∉ F) (wt : w u v * 16 = 17) :
    forces G H w 3 5 u v F := by
  refine ⟨sz, nu, nv, lt_of_lt_of_le ?_ (full_barrier kind hu hv low input out)⟩
  by_contra! bad
  have h := mul_le_mul' bad (le_refl (16 : ℝ≥0∞))
  rw [mul_assoc,wt] at h
  norm_num at h
end
end VFTEmulators.FilterFan
