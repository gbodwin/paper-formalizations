import OnlineReachabilityPreservers.CornerReserve

/-! Quantitative iteration. All four roles are available in the
preceding layer, using only incidences still present there. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
variable {n p k B r i j : ℕ} {rows : Family n p}

noncomputable def layer (rows : Family n p) (k r : ℕ) : ℕ → Finset (Point n p)
  | 0 => pieceIncidences rows univ
  | j+1 => core rows k r (layer rows k r j)

theorem nested (rows : Family n p) (k r : ℕ) (le : i ≤ j) :
    layer rows k r j ⊆ layer rows k r i := by
  induction j,le using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [layer]
    exact fun _ e => ih (core_mem.mp e).1

theorem within (rows : Family n p) (k r j : ℕ) :
    layer rows k r j ⊆ pieceIncidences rows univ :=
  (nested rows k r (Nat.zero_le j)).trans (by rw [layer])

theorem account (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B) (r j : ℕ) :
    mass rows ≤ (layer rows k r j).card + j * price r * B := by
  induction j with
  | zero =>
    rw [layer,pieceIncidences_card ss]
    simp [mass]
  | succ j ih =>
    have h := prune ss full (within rows k r j) r
    rw [layer,Nat.succ_mul,add_mul]
    omega

end OnlineReachabilityPreservers.Comparison.Corner
