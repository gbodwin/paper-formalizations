import OnlineReachabilityPreservers.ButtressCleaning
import OnlineReachabilityPreservers.ButtressMasks

/-! A footprint on shorter lists still has all of its witnesses on the
longer lists. Transfer from a random restriction back to a prescribed one. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset IncidenceSample Peel
open scoped Classical
variable {n p k r g h : ℕ} {half : Bool} {rows u : Fin p → List (Fin n)}

noncomputable def mask (rows : Fin p → List (Fin n)) (P : Fin p × Fin n → Prop) (i : Fin p) :=
  (rows i).filter fun x => decide (P (i,x))

theorem mem_mask {P : Fin p × Fin n → Prop} {x : Fin p × Fin n} :
    x ∈ cells (mask rows P) ↔ x ∈ cells rows ∧ P x := by
  simp [cells,mem_pieceIncidences,mask]

theorem restrict {P Q : Fin p × Fin n → Prop} (le : ∀ x, P x → Q x) (j : Fin p) :
    (mask rows P j).Sublist (mask rows Q j) := by
  have eq : (mask rows Q j).filter (fun x => decide (P (j,x))) = mask rows P j := by
    unfold mask
    rw [List.filter_filter]
    congr 1
    funext x
    by_cases yes : P (j,x)
    · simp [yes,le _ yes]
    simp [yes]
  rw [← eq]
  exact List.filter_sublist

theorem liftFootprints (sub : ∀ j, (u j).Sublist (rows j)) :
    splitSets half k u ⊆ splitSets half k rows := by
  intro e m
  obtain ⟨a,under,rest⟩ := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,a,fun j => (under j).trans (sub j),rest⟩

theorem liftStar {S : Finset (Fin p × Fin n)} {x : Fin p × Fin n}
    (sub : ∀ j, (u j).Sublist (rows j))
    (star : Star (splitSets half k u) (S ∩ cells u) x r) :
    Star (splitSets half k rows) (S ∩ cells rows) x r := by
  obtain ⟨e,m,dis⟩ := star
  refine ⟨e,fun i => ⟨liftFootprints sub (m i).1,(m i).2.1.trans ?_,(m i).2.2⟩,dis⟩
  refine inter_subset_inter Subset.rfl ?_
  exact fun y my => mem_pieceIncidences.mpr ⟨mem_univ _,(sub _).subset (mem_pieceIncidences.mp my).2⟩

noncomputable def avoid (rows : Fin p → List (Fin n)) (B : Finset (Fin p)) (D : Finset (Fin n)) :=
  mask rows fun y => y.1 ∉ B ∧ y.2 ∉ D

def Resistant (half : Bool) (k r h g : ℕ) (rows : Fin p → List (Fin n))
    (S : Finset (Fin p × Fin n)) :=
  ∀ x ∈ S, ∀ B : Finset (Fin p), ∀ D : Finset (Fin n), x.1 ∉ B → x.2 ∉ D →
    B.card ≤ h → D.card ≤ g →
    Star (splitSets half k (avoid rows B D)) (S ∩ cells (avoid rows B D)) x r

end OnlineReachabilityPreservers.Buttress
