import OnlineReachabilityPreservers.LastArcSelection

/-! Select one color on the original incidences. A coloring only has
to separate the six incidences of the triangles whose last arc is latest. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison RowBand
variable {original : Family n p} {q : ℕ}

/-- All the other transitive triangles, along with directed cycles, are allowed. -/
def Separate (original : Family n p) (color : Fin p → Fin n → Fin q) :=
  ∀ ⦃i j a x y z⦄, Rising original i j a x y z → ∀ d, color i x = d → color i y = d →
    color j y = d → color j z = d → color a x = d → color a z = d → False

def NoRise (original : Family n p) :=
  ∀ ⦃i j a x y z⦄, Rising original i j a x y z → False

theorem pull (ss : ∀ i, (original i).Nodup) (part : ∀ i, (rows i).Sublist (original i))
    (e : Rising rows i j a x y z) : Rising original i j a x y z := by
  obtain ⟨t,f,l⟩ := e
  have lift {i x y} (h : Before rows i x y) := listBefore_of_sublist (ss i) (part i) h
  exact ⟨⟨t.ij,t.ai,t.aj,lift t.first,lift t.last,lift t.direct⟩,f,l⟩

theorem select_color (ss : ∀ i, (original i).Nodup)
    (hq : 0 < q) {color : Fin p → Fin n → Fin q} (ok : Separate original color) :
    ∃ rows, (∀ i, (rows i).Sublist (original i)) ∧ NoRise rows ∧
      mass original ≤ q * mass rows := by
  let A (d : Fin q) (i : Fin p) := (original i).filter fun x => decide (color i x = d)
  have sub (d i) : (A d i).Sublist (original i) := List.filter_sublist
  have per (i) : (original i).length = ∑ d, (A d i).length := by
    rw [← List.toFinset_card_of_nodup (ss i),card_eq_sum_card_fiberwise (f := color i)
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [← List.toFinset_card_of_nodup ((sub d i).nodup (ss i))]
    congr 1
    ext x
    simp [A]
  have all : mass original = ∑ d, mass (A d) := by
    unfold mass
    rw [sum_comm (s := (univ : Finset (Fin q)))]
    exact sum_congr rfl fun i _ => per i
  obtain ⟨d,_,top⟩ := exists_max_image univ (fun d => mass (A d))
    (show (univ : Finset (Fin q)).Nonempty from ⟨⟨0,hq⟩,mem_univ _⟩)
  refine ⟨A d,sub d,?_,?_⟩
  · intro i j a x y z e
    have same {r u} (on : u ∈ A d r) : color r u = d := of_decide_eq_true (List.mem_filter.mp on).2
    exact ok (pull ss (sub d) e) d (same e.1.first.1) (same e.1.first.2.1) (same e.1.last.1)
      (same e.1.last.2.1) (same e.1.direct.1) (same e.1.direct.2.1)
  rw [all]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (g := fun _ => mass (A d)) top

theorem no_rise (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hp : 0 < p) (long : p ≤ mass original) (ok : NoRise original) :
    Flat n p 6 (mass original) (8*512^2) := by
  rcases prepare ss free hp long with done|⟨src,rows,stage⟩
  · exact done.weaken (by decide)
  obtain ⟨base,ready⟩ := stage.lower ss free (out := rows) (fun _ => List.Sublist.refl _)
  refine LastArc.flat (fun i => (stage.source i).nodup (ss i)) base stage.kept ready hp long
    (sum_le_sum fun i _ => (stage.source i).length_le) stage.active ?_
  intro i j a x y z e
  exact ok (pull ss (fun i => (stage.kept i).trans (stage.source i)) e.1)

end OnlineReachabilityPreservers.LastArc
