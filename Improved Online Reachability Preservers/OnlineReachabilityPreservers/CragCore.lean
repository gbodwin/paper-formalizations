import OnlineReachabilityPreservers.CragIndependent

/-! Force many return witnesses on one common set of incidences.
The tests for dominance always refer to the same full source. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}
open Comparison RowBand IncidenceSample
variable {original mid : Family n p} {r h g : ℕ}

open Peel Buttress
open scoped Classical

def Core (src : Fin p → List (Fin n)) (r h g : ℕ) :=
  ∃ S ⊆ cells src, (cells src).card < 2*S.card ∧
    ∀ x ∈ S, ∀ B : Finset (Fin p), ∀ D : Finset (Fin n), x.1 ∉ B → x.2 ∉ D →
      B.card ≤ h → D.card ≤ g → Star (edges src) (S ∩ cells (avoid src B D)) x r

theorem persistent (ph : 0 < h) (pg : 0 < g)
    (hit : Large (fun _ => edges src) r (16*h*g)
      (fun f : Trial p n h g => cells (mask src (Active f))) (cells src)) :
    Core src r h g := by
  obtain ⟨S,part,big,rich⟩ := hit
  refine ⟨S,part,big,?_⟩
  intro x on B D i v small few
  by_contra no
  apply (rich x on).not_ge
  apply (joint ph pg x B D i v small few).trans
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro f m
  obtain ⟨yes,avoidance⟩ := control m
  refine mem_filter.mpr ⟨mem_univ _,mem_mask.mpr ⟨part on,yes⟩,?_⟩
  rintro ⟨E,ok,dis⟩
  apply no
  refine ⟨E,fun j => ⟨(ok j).1,(ok j).2.1.trans (inter_subset_inter Subset.rfl ?_),
    (ok j).2.2⟩,dis⟩
  intro y hit
  obtain ⟨old,alive⟩ := mem_mask.mp hit
  exact mem_mask.mpr ⟨old,avoidance y alive⟩

def factor (r h g : ℕ) := 2*(r*(16*h*g))

theorem extract (nd : ∀ j, (src j).Nodup) (pr : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (few : ¬ Core src r h g) :
    ∃ keep, (∀ i, (keep i).Sublist (src i)) ∧
      Comparison.mass src ≤ factor r h g*Comparison.mass keep ∧ Independent src keep := by
  let _ : NeZero (2*h) := ⟨by omega⟩
  let _ : NeZero (2*g) := ⟨by omega⟩
  obtain ⟨f,C,sub,pay,off⟩ := Buttress.select (fun _ => Crag.nonempty) pr
    (fun hit => few (persistent ph pg hit))
  let keep := mask src (· ∈ C)
  have under i : (keep i).Sublist (src i) := List.filter_sublist
  have same : cells keep = C := by
    ext x
    exact mem_mask.trans ⟨And.right,fun m => ⟨(mem_mask.mp (sub m)).1,m⟩⟩
  refine ⟨keep,under,?_,?_⟩
  · unfold cells at pay same
    rw [pieceIncidences_card nd,← same,pieceIncidences_card (fun j => (under j).nodup (nd j))] at pay
    exact pay
  intro F hit inc
  exact off F hit (inc.trans same.subset)

end OnlineReachabilityPreservers.Crag
