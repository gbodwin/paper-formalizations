import OnlineReachabilityPreservers.WindowPairSelection
import OnlineReachabilityPreservers.TerminalCutWindow

/-! The cutoff-nine collision test in terms of the ordered entrance ranks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset TerminalCut
open scoped Classical
variable {p : ℕ} {V : Type} [LinearOrder V] {s : Finset (Fin p)}
  {rows : Fin p → List V} {v : V} {i R : Fin p} {t : ℕ}

/-- Count predecessors among the retained paths. Clip at the rank of
the incoming path since a problematic arrival is at least as late as
the competing direct path. -/
noncomputable def score (s : Finset (Fin p)) (rows : Fin p → List V)
    (v : V) (t : ℕ) (i : Fin p) :=
  min (rank s i) ((univ.filter (Possible rows t v i)).sup (rank s))

theorem ordered (s : Finset (Fin p)) (rows : Fin p → List V) (v : V) :
    Ordered s (score s rows v 2) (score s rows v 3) := by
  intro i
  refine ⟨min_le_min le_rfl ?_,min_le_left ..⟩
  apply Finset.sup_le
  intro R h
  obtain ⟨a,len,rest⟩ := (mem_filter.mp h).2
  exact le_sup (f:=rank s) (mem_filter.mpr ⟨mem_univ _,⟨a,by omega,rest⟩⟩)

theorem arrival (s : Finset (Fin p)) (late : R ≤ i) (enter : Possible rows t v i R) :
    rank s R ≤ score s rows v t i :=
  le_min (predecessor_count_mono s late)
    (le_sup (f:=rank s) (mem_filter.mpr ⟨mem_univ _,enter⟩))

theorem departure (s : Finset (Fin p)) (top : ∀ S, Possible rows t v i S → S ≤ R) :
    score s rows v t i ≤ rank s R := by
  refine (min_le_right ..).trans (Finset.sup_le ?_)
  intro S h
  exact predecessor_count_mono s (top S (mem_filter.mp h).2)

end OnlineReachabilityPreservers.WindowPair
