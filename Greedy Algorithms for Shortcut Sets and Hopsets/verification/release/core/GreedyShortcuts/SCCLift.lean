import GreedyShortcuts.DirectedLift
import GreedyShortcuts.CanonicalSegments

/-! The representative-star reduction for any finite presentation of the
strongly connected components. The arcs of the condensation come from input
edges, so a condensation edge can be lifted in at most three hops. -/
namespace GreedyShortcuts.SCCLift

open Finset SimpleGraph DirectedPaths CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

structure Condensation {V : Type*} (G : V → V → Prop) (Q : Type*) where
  project : V → Q
  representative : Q → V
  project_representative : ∀ a, project (representative a) = a
  representative_mutual : ∀ v,
    Reachable G (representative (project v)) v ∧ Reachable G v (representative (project v))
  project_of_mutual : ∀ {u v}, Reachable G u v → Reachable G v u → project u = project v

namespace Condensation

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {G : V → V → Prop} (C : Condensation G Q)

omit [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] in
theorem representative_injective : Function.Injective C.representative := by
  intro a b h
  simpa only [C.project_representative] using congrArg C.project h

include C in
omit [DecidableEq V] [DecidableEq Q] in
theorem component_card : Fintype.card Q ≤ Fintype.card V :=
  Fintype.card_le_of_injective _ C.representative_injective

omit [Fintype Q] [DecidableEq Q] in
theorem project_eq_iff (u v : V) : C.project u = C.project v ↔ Reachable G u v ∧ Reachable G v u := by
  constructor
  · intro he
    have hu := C.representative_mutual u
    have hv := C.representative_mutual v
    rw [he] at hu
    exact ⟨reachable_trans hu.2 hv.1,reachable_trans hv.2 hu.1⟩
  · exact fun h => C.project_of_mutual h.1 h.2

def graph (a b : Q) : Prop :=
  ∃ u v, G u v ∧ C.project u = a ∧ C.project v = b

omit [Fintype Q] [DecidableEq Q] in
theorem edge_lift {a b : Q} (h : C.graph a b) :
    Reachable G (C.representative a) (C.representative b) := by
  obtain ⟨u,v,huv,rfl,rfl⟩ := h
  exact reachable_trans (C.representative_mutual u).1
    (reachable_trans (reachable_edge huv) (C.representative_mutual v).2)

theorem reachable_lift {a b : Q} (h : Reachable C.graph a b) :
    Reachable G (C.representative a) (C.representative b) :=
  DirectedLift.reachable C.representative (fun _ _ => C.edge_lift) h

theorem acyclic : Acyclic C.graph := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  intro a b hab hba
  simpa only [C.project_representative] using
    C.project_of_mutual (C.reachable_lift hab) (C.reachable_lift hba)

theorem reachable_project {s t : V} (h : Reachable G s t) :
    Reachable C.graph (C.project s) (C.project t) :=
  DirectedLift.reachable C.project
    (fun u v huv => reachable_edge ⟨u,v,huv,rfl,rfl⟩) h

def stars : Finset (V × V) :=
  ((Finset.univ.image fun v => (v,C.representative (C.project v))) ∪
    (Finset.univ.image fun v => (C.representative (C.project v),v))).filter (fun e => e.1 ≠ e.2)

omit [Fintype Q] [DecidableEq Q] in
theorem stars_legal : C.stars ⊆ candidates G := by
  intro e he
  obtain ⟨he,hne⟩ := Finset.mem_filter.mp he
  apply (mem_candidates G e).mpr
  refine ⟨hne,?_⟩
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
    exact (C.representative_mutual v).2
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
    exact (C.representative_mutual v).1

omit [Fintype Q] [DecidableEq Q] in
theorem stars_card : C.stars.card ≤ 2*Fintype.card V := by
  calc
    C.stars.card ≤ ((Finset.univ.image fun v => (v,C.representative (C.project v))) ∪
      (Finset.univ.image fun v => (C.representative (C.project v),v))).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ.image fun v => (v,C.representative (C.project v))).card +
      (Finset.univ.image fun v => (C.representative (C.project v),v)).card := Finset.card_union_le _ _
    _ ≤ Fintype.card V + Fintype.card V := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2*Fintype.card V := by omega

omit [Fintype Q] [DecidableEq Q] in
theorem to_representative (v : V) :
    ∃ p : DWalk v (C.representative (C.project v)), Allowed (augment G C.stars) p ∧ p.length ≤ 1 := by
  by_cases he : v = C.representative (C.project v)
  · exact ⟨(Walk.nil : DWalk v v).copy rfl he,by simp [Allowed],by simp⟩
  · apply DirectedLift.edge_walk
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩),he⟩)

omit [Fintype Q] [DecidableEq Q] in
theorem from_representative (v : V) :
    ∃ p : DWalk (C.representative (C.project v)) v, Allowed (augment G C.stars) p ∧ p.length ≤ 1 := by
  by_cases he : C.representative (C.project v) = v
  · exact ⟨(Walk.nil : DWalk v v).copy he.symm rfl,by simp [Allowed],by simp⟩
  · apply DirectedLift.edge_walk
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩),he⟩)

omit [Fintype Q] [DecidableEq Q] in
theorem edge_three_hops {a b : Q} (hab : C.graph a b) :
    ∃ p : DWalk (C.representative a) (C.representative b),
      Allowed (augment G C.stars) p ∧ p.length ≤ 3 := by
  obtain ⟨u,v,huv,rfl,rfl⟩ := hab
  obtain ⟨p,hp,hp1⟩ := C.from_representative u
  obtain ⟨q,hq,hq1⟩ := DirectedLift.edge_walk (G := augment G C.stars) (s := u) (t := v) (Or.inl huv)
  obtain ⟨r,hr,hr1⟩ := C.to_representative v
  refine ⟨p.append (q.append r),(allowed_append _ _ _).mpr ⟨hp,(allowed_append _ _ _).mpr ⟨hq,hr⟩⟩,?_⟩
  simp only [Walk.length_append]
  omega

def lifted (J : Finset (Q × Q)) : Finset (V × V) :=
  C.stars ∪ DirectedMap.edges C.representative J

theorem mapped_legal {J : Finset (Q × Q)} (hJ : J ⊆ candidates C.graph) :
    DirectedMap.edges C.representative J ⊆ candidates G := by
  intro e he
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
  have hh := (mem_candidates C.graph (a,b)).mp (hJ hab)
  exact (mem_candidates G _).mpr ⟨fun he => hh.1 (C.representative_injective he),C.reachable_lift hh.2⟩

theorem lifted_legal {J : Finset (Q × Q)} (hJ : J ⊆ candidates C.graph) :
    C.lifted J ⊆ candidates G :=
  Finset.union_subset C.stars_legal (C.mapped_legal hJ)

theorem lifted_card (J : Finset (Q × Q)) : (C.lifted J).card ≤ 2*Fintype.card V + J.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add C.stars_card (DirectedMap.edges_card_le _ _))

omit [Fintype Q] [DecidableEq Q] in
theorem augment_star_mono (J : Finset (Q × Q)) (u v : V) :
    augment G C.stars u v → augment G (C.lifted J) u v :=
  fun h => h.elim Or.inl (fun he => Or.inr (Finset.mem_union_left _ he))

theorem augmented_edge_three_hops (J : Finset (Q × Q)) {a b : Q} (hab : augment C.graph J a b) :
    ∃ p : DWalk (C.representative a) (C.representative b),
      Allowed (augment G (C.lifted J)) p ∧ p.length ≤ 3 := by
  rcases hab with hab | hab
  · obtain ⟨p,hp,hp3⟩ := C.edge_three_hops hab
    exact ⟨p,allowed_mono (C.augment_star_mono J) hp,hp3⟩
  · obtain ⟨p,hp,hp1⟩ := DirectedLift.edge_walk (G := augment G (C.lifted J))
      (s := C.representative a) (t := C.representative b)
      (Or.inr (Finset.mem_union_right _ (DirectedMap.mem_edges _ _ hab)) :
        augment G (C.lifted J) (C.representative a) (C.representative b))
    exact ⟨p,hp,hp1.trans (by decide)⟩

theorem lifted_hop_bound (J : Finset (Q × Q))
    (β : ℕ) (hβ : ∀ a b, Reachable C.graph a b → hopDist (augment C.graph J) a b ≤ β)
    {s t : V} (hr : Reachable G s t) : hopDist (augment G (C.lifted J)) s t ≤ 3*β+2 := by
  have hc := C.reachable_project hr
  have hc' := reachable_augment C.graph J hc
  let p := canonical (augment C.graph J) (C.project s) (C.project t) hc'
  have hp := canonical_optimal (augment C.graph J) (C.project s) (C.project t) hc'
  have hpβ : p.length ≤ β := by simpa only [hopDist_eq _ hc'] using hβ _ _ hc
  obtain ⟨q,hq,hq3⟩ := DirectedLift.bounded C.representative 3
    (fun _ _ => C.augmented_edge_three_hops J) p hp.1
  obtain ⟨l,hl,hl1⟩ := C.to_representative s
  obtain ⟨r,hr',hr1⟩ := C.from_representative t
  have hw := hopDist_le_walk (augment G (C.lifted J)) (l.append (q.append r))
    ((allowed_append _ _ _).mpr ⟨allowed_mono (C.augment_star_mono J) hl,
      (allowed_append _ _ _).mpr ⟨hq,allowed_mono (C.augment_star_mono J) hr'⟩⟩)
  simp only [Walk.length_append] at hw
  omega

end Condensation
end GreedyShortcuts.SCCLift
