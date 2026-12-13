import OnlineReachabilityPreservers.CornerLayers

/-! An adaptive extension test. One may return to any earlier
incidence, choose a new role and request another bridge. Except for
the selected path and vertex, all labels must be fresh. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k B r j : ℕ} {rows : Family n p}

def Play (rows : Family n p) (k : ℕ) :
    ℕ → Finset (Point n p) → Finset (Fin p) → Finset (Fin n) → Prop
  | 0, _, _, _ => True
  | j+1, A, U, V =>
    ∀ e ∈ A, ∀ role : Role, ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d,
      root role b = e ∧ Disjoint (labels b) (U.erase e.1) ∧
      Disjoint (vertices b) (V.erase e.2) ∧
      ∃ T ⊆ pieceIncidences rows univ, InSet T b ∧
        Play rows k j (A ∪ T) (U ∪ labels b) (V ∪ vertices b)

theorem extend {A : Finset (Point n p)} {U : Finset (Fin p)} {V : Finset (Fin n)}
    (sub : A ⊆ layer rows k r j)
    (pu : U.card + j*k ≤ r) (pv : V.card + j*k ≤ r) : Play rows k j A U V := by
  induction j generalizing A U V with
  | zero => exact True.intro
  | succ j ih =>
    rw [Play]
    intro e he role
    have on := sub he
    rw [layer] at on
    have supply := (core_mem.mp on).2 role
    rw [Nat.succ_mul] at pu pv
    obtain ⟨d,lim,b,valid,eq,left,right⟩ := supply (U.erase e.1) (V.erase e.2)
      (by simp) (by simp)
      ((card_erase_le ..).trans (by omega)) ((card_erase_le ..).trans (by omega))
    refine ⟨d,lim,b,eq,left,right,layer rows k r j,within ..,valid,?_⟩
    have old := sub.trans (nested rows k r (Nat.le_succ j))
    have ⟨l,v⟩ := sizes b lim
    exact ih (union_subset old Subset.rfl)
      (by have := card_union_le U (labels b);omega)
      (by have := card_union_le V (vertices b);omega)

/-- All but a bounded multiple of the full maximum can serve as
starting points for every sequence of j adaptive requests. -/
theorem supply (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B) (j : ℕ) :
    ∃ A ⊆ pieceIncidences rows univ, mass rows ≤ A.card + j*price (j*k)*B ∧
      Play rows k j A ∅ ∅ :=
  ⟨_,within ..,account ss full (j*k) j,extend Subset.rfl (by simp) (by simp)⟩

end OnlineReachabilityPreservers.Comparison.Corner
