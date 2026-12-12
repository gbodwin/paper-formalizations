import OnlineReachabilityPreservers.RavelLayerOutput
import OnlineReachabilityPreservers.DetourLayer

/-! Permit different exceptional rows, vertices, or other incidence
classes for each occurrence. Resolve them by one common cut. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
variable {n p L D h C : ℕ} {K : Type*} [DecidableEq K]
    {rows : Fin p → List (Fin n)} {key : Fin p × Fin n → K}

def without (rows : Fin p → List (Fin n)) (key : Fin p × Fin n → K) (B : Finset K) (j : Fin p) :=
  (rows j).filter fun z => decide (key (j,z) ∉ B)

/-- A source can discard up to h classes locally before testing its
matching number. Its own class must be preserved. -/
def shielded (rows : Fin p → List (Fin n)) (key : Fin p × Fin n → K)
    (L h D : ℕ) (a : Fin p × Fin n) : Prop :=
  ∃ B : Finset K, key a ∉ B ∧ B.card ≤ h ∧ width (without rows key B) L a.1 a.2 ≤ D

noncomputable def sheltered (rows : Fin p → List (Fin n)) (key : Fin p × Fin n → K)
    (L h D : ℕ) :=
  (pieceIncidences rows univ).filter (shielded rows key L h D)

theorem local_cut [Fintype K] (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) (L D : ℕ)
    (key : Fin p × Fin n → K) :
    ∃ kept : Fin p → List (Fin n), (∀ j, (kept j).Sublist (rows j)) ∧
      (sheltered rows key L h D).card ≤ 4*h*total kept ∧
      ∀ i x, x ∈ kept i → ∃ B, width (without rows key B) L i x ≤ D ∧
        ∀ j, (kept j).Sublist (without rows key B j) := by
  let P := shielded rows key L h D
  let selected (i : Fin p) := (rows i).filter fun x => decide (P (i,x))
  have select (i) : (selected i).Sublist (rows i) := List.filter_sublist
  have nd (i) := (select i).nodup (ss i)
  have eq : pieceIncidences selected univ = sheltered rows key L h D := by
    ext a
    simp only [mem_pieceIncidences,selected,List.mem_filter,decide_eq_true_eq,sheltered,
      mem_filter,mem_univ,true_and,P]
  have choice (a : Fin p × Fin n) :
      ∃ B : Finset K, key a ∉ B ∧ B.card ≤ h ∧ (P a → width (without rows key B) L a.1 a.2 ≤ D) := by
    by_cases good : P a
    · obtain ⟨B,off,size,le⟩ := good
      exact ⟨B,off,size,fun _ => le⟩
    exact ⟨∅,by simp,by simp,fun yes => (good yes).elim⟩
  choose bad off size limit using choice
  obtain ⟨kept,sub,gain,apart⟩ := Detour.cut_incidence key nd pos bad off size
  refine ⟨kept,fun j => (sub j).trans (select j),?_,?_⟩
  · rw [← eq,pieceIncidences_card nd]
    exact gain
  intro i x hx
  have mark : P (i,x) := of_decide_eq_true (List.mem_filter.mp ((sub i).subset hx)).2
  refine ⟨bad (i,x),limit _ mark,fun j => ?_⟩
  let keep (z : Fin n) := decide (key (j,z) ∉ bad (i,x))
  have same : (kept j).filter keep = kept j :=
    List.filter_eq_self.mpr fun z hz => decide_eq_true (apart i x hx j z hz)
  have fit := ((sub j).trans (select j)).filter keep
  rw [same] at fit
  exact fit

end OnlineReachabilityPreservers.Ravel
