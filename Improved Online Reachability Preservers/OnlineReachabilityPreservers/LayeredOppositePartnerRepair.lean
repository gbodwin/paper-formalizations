import OnlineReachabilityPreservers.ColoredRectangularOwnerSupport
import OnlineReachabilityPreservers.HalfFiveLocalVertexGroups
import OnlineReachabilityPreservers.HighGirthSupportTemplate

/-! Transport of opposite comparisons and ordered sublist repairs through high-girth supports. -/

namespace OnlineReachabilityPreservers

open scoped BigOperators Prod.Lex

section

variable {w q radius : ℕ} {V : Type*}
variable [DecidableEq V] [DecidableEq (RectangularSupportGroup w q radius)]

/-- Opposite comparisons in the layered system can only compare labels from
one owner. Four shared incidences would create an owner-support four-cycle. -/
theorem rectangularLayeredRows_opposite_owner_eq {tile : Fin q → List V}
    (longRadius : 4 ≤ radius) {i j : LayeredRow w q radius}
    {a b : LayeredOwner w q radius} {x y : V}
    (forward : SourceAudit.BeforeIn (rectangularLayeredRows tile) i (a,x) (b,y))
    (backward : SourceAudit.BeforeIn (rectangularLayeredRows tile) j (b,y) (a,x)) :
    a = b := by
  have different : i ≠ j := by
    intro same
    subst j
    exact lt_asymm forward.2.2 backward.2.2
  by_contra ownersApart
  have girth : (4 : ℕ∞) < (pathIncidenceGraph
      (rectangularLayeredOwnerSupport (w := w) (q := q) (radius := radius))).egirth :=
    (show (4 : ℕ∞) ≤ (radius : ℕ∞) by exact_mod_cast longRadius).trans_lt
      (rectangularLayeredOwnerSupport_egirth (by omega : 0 < radius))
  exact different (pathIncidenceGraph_unique_intersections_of_egirth girth ownersApart
    (rectangularLayeredOwnerSupport_mem.mpr (rectangularLayeredRows_mem.mp forward.1).2)
    (rectangularLayeredOwnerSupport_mem.mpr (rectangularLayeredRows_mem.mp forward.2.1).2)
    (rectangularLayeredOwnerSupport_mem.mpr (rectangularLayeredRows_mem.mp backward.2.1).2)
    (rectangularLayeredOwnerSupport_mem.mpr (rectangularLayeredRows_mem.mp backward.1).2))

/-- At a fixed layered vertex, the exact opposite relation comes from its
original vertex in the rows incident to that owner. -/
theorem rectangularLayeredRows_oppositeAtVertex_iff {tile : Fin q → List V}
    (longRadius : 4 ≤ radius) (simple : ∀ c, (tile c).Nodup)
    {i j : LayeredRow w q radius} {owner : LayeredOwner w q radius} {x : V} :
    OppositeAtVertex (rectangularLayeredRows tile) (owner,x) i j ↔
      rectangularLayer owner (ofLex i).1 = i ∧ rectangularLayer owner (ofLex j).1 = j ∧
        OppositeAtVertex tile x (ofLex i).1 (ofLex j).1 := by
  constructor
  · rintro ⟨⟨a,y⟩, pair⟩
    rcases pair with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · have same := rectangularLayeredRows_opposite_owner_eq longRadius hi hj
      subst a
      exact ⟨(rectangularLayeredRows_mem.mp hi.1).2,
        (rectangularLayeredRows_mem.mp hj.2.1).2,
        ⟨y, Or.inl ⟨rectangularLayeredRows_step_of_same_owner simple hi,
          rectangularLayeredRows_step_of_same_owner simple hj⟩⟩⟩
    · have same := rectangularLayeredRows_opposite_owner_eq longRadius hj hi
      subst a
      exact ⟨(rectangularLayeredRows_mem.mp hi.2.1).2,
        (rectangularLayeredRows_mem.mp hj.1).2,
        ⟨y, Or.inr ⟨rectangularLayeredRows_step_of_same_owner simple hj,
          rectangularLayeredRows_step_of_same_owner simple hi⟩⟩⟩
  · rintro ⟨hi, hj, y, pair⟩
    refine ⟨(owner,y), pair.imp ?_ ?_⟩
    · exact fun h => ⟨rectangularLayeredRows_step simple owner hi h.1,
        rectangularLayeredRows_step simple owner hj h.2⟩
    · exact fun h => ⟨rectangularLayeredRows_step simple owner hj h.1,
        rectangularLayeredRows_step simple owner hi h.2⟩

/-- Layering preserves the property that each incidence has at most one
opposite partner. -/
theorem rectangularLayeredRows_uniqueOppositePartnersAtVertices {tile : Fin q → List V}
    (longRadius : 4 ≤ radius) (simple : ∀ c, (tile c).Nodup)
    (unique : UniqueOppositePartnersAtVertices tile) :
    UniqueOppositePartnersAtVertices (rectangularLayeredRows (w := w) (radius := radius) tile) := by
  rintro ⟨owner,x⟩ i j k hj hk
  obtain ⟨_, jLayer, jLocal⟩ := (rectangularLayeredRows_oppositeAtVertex_iff longRadius simple).mp hj
  obtain ⟨_, kLayer, kLocal⟩ := (rectangularLayeredRows_oppositeAtVertex_iff longRadius simple).mp hk
  exact jLayer.symm.trans ((congrArg (rectangularLayer owner) (unique jLocal kLocal)).trans kLayer)

end

section Supports

variable {n t : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]

/-- The row carrying an opposite comparison within a support is determined
by its local partner. A different support cannot supply two shared labels. -/
theorem supportTemplateRows_oppositeAtVertex_iff {template : Fin t → List U}
    {embed : Fin n → U ↪ V} {supports : Fin n → List V}
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x ∈ supports g)
    (girth : (4 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    {g : Fin n} {x : U} {i : Fin t} {j : Fin (n*t)} :
    OppositeAtVertex (supportTemplateRows template embed) (embed g x) (finProdFinEquiv (g,i)) j ↔
      ∃ k : Fin t, j = finProdFinEquiv (g,k) ∧ OppositeAtVertex template x i k := by
  let raw := supportTemplateRows template embed
  let i' : Fin (n*t) := finProdFinEquiv (g,i)
  have iRows : raw i' = (template i).map (embed g) := by
    simp [raw,i',supportTemplateRows]
  have occupied {j : Fin (n*t)} {label : V} (on : label ∈ raw j) :
      label ∈ supports (finProdFinEquiv.symm j).1 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp on
    exact covered _ v
  have withLocal {k : Fin t} {a b : U} :
      SourceAudit.BeforeIn raw (finProdFinEquiv (g,k)) (embed g a) (embed g b) ↔
        SourceAudit.BeforeIn template k a b := by
    simpa [SourceAudit.BeforeIn,raw,supportTemplateRows] using
      mappedTemplate_before_iff (embed g) (i := k) (x := a) (y := b) (simple k)
  constructor
  · rintro ⟨y,pair⟩
    have memberships : y ∈ raw i' ∧ y ∈ raw j ∧ embed g x ∈ raw j ∧ embed g x ≠ y := by
      rcases pair with ⟨hi,hj⟩ | ⟨hj,hi⟩
      · exact ⟨hi.2.1, hj.1, hj.2.1, listBefore_ne hi⟩
      · exact ⟨hi.1, hj.2.1, hj.1, (listBefore_ne hi).symm⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (iRows ▸ memberships.1)
    have owner : g = (finProdFinEquiv.symm j).1 := by
      by_contra apart
      exact memberships.2.2.2 (pathIncidenceGraph_unique_intersections_of_egirth girth apart
        (covered g x) (occupied memberships.2.2.1) (covered g v) (occupied memberships.2.1))
    let k := (finProdFinEquiv.symm j).2
    have encode : j = finProdFinEquiv (g,k) := by
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext owner.symm rfl
    refine ⟨k,encode,v,?_⟩
    rw [encode] at pair
    exact pair.imp (fun h => ⟨withLocal.mp h.1,withLocal.mp h.2⟩)
      (fun h => ⟨withLocal.mp h.1,withLocal.mp h.2⟩)
  · rintro ⟨k,rfl,v,pair⟩
    exact ⟨embed g v, pair.imp (fun h => ⟨withLocal.mpr h.1,withLocal.mpr h.2⟩)
      (fun h => ⟨withLocal.mpr h.1,withLocal.mpr h.2⟩)⟩

/-- Placing one copy in every support preserves at most one opposite
partner per incidence. The embedding need only be injective within a support. -/
theorem supportTemplateRows_uniqueOppositePartnersAtVertices {template : Fin t → List U}
    {embed : Fin n → U ↪ V} {supports : Fin n → List V}
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x ∈ supports g)
    (girth : (4 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (unique : UniqueOppositePartnersAtVertices template) :
    UniqueOppositePartnersAtVertices (supportTemplateRows template embed) := by
  intro x i j k hj hk
  obtain ⟨⟨g,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  have present : x ∈ supportTemplateRows template embed (finProdFinEquiv (g,r)) := by
    obtain ⟨_,⟨hi,_⟩ | ⟨_,hi⟩⟩ := hj
    · exact hi.1
    · exact hi.2.1
  simp only [supportTemplateRows,Equiv.symm_apply_apply] at present
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp present
  obtain ⟨a,rfl,ja⟩ := (supportTemplateRows_oppositeAtVertex_iff simple covered girth).mp hj
  obtain ⟨b,rfl,kb⟩ := (supportTemplateRows_oppositeAtVertex_iff simple covered girth).mp hk
  exact congrArg (fun slot => finProdFinEquiv (g,slot)) (unique ja kb)

end Supports

section Nested

variable {n t w radius : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]
variable [Fintype (RectangularSupportGroup w (n*t) radius)]
variable [DecidableEq (RectangularSupportGroup w (n*t) radius)]

/-- A local opposite-partner repair transports through both the embedded
supports and the chronological layers. Every original and retained cell
is copied with the same multiplicity, so the entire retention ratio lifts. -/
theorem supportTemplateRows_layered_partner_repair {template kept : Fin t → List U}
    {embed : Fin n → U ↪ V} {supports : Fin n → List V} {numerator denominator : ℕ}
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x ∈ supports g)
    (girth : (4 : ℕ∞) < (pathIncidenceGraph supports).egirth) (longRadius : 4 ≤ radius)
    (sub : ∀ i, (kept i).Sublist (template i)) (unique : UniqueOppositePartnersAtVertices kept)
    (mass : numerator * (∑ i, (template i).length) ≤ denominator * (∑ i, (kept i).length)) :
    let original := rectangularLayeredRows (w := w) (radius := radius) (supportTemplateRows template embed)
    let repaired := rectangularLayeredRows (w := w) (radius := radius) (supportTemplateRows kept embed)
    (∀ i, (repaired i).Sublist (original i)) ∧ UniqueOppositePartnersAtVertices repaired ∧
      numerator * (∑ i, (original i).length) ≤ denominator * (∑ i, (repaired i).length) := by
  let family := supportTemplateRows template embed
  let selected := supportTemplateRows kept embed
  have innerSub (i : Fin (n*t)) : (selected i).Sublist (family i) :=
    (sub (finProdFinEquiv.symm i).2).map _
  have keptSimple (i : Fin t) := (sub i).nodup (simple i)
  have innerSimple (i : Fin (n*t)) : (selected i).Nodup :=
    (keptSimple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  refine ⟨fun i => List.Sublist.flatMap_right _ (fun a _ => (innerSub (ofLex i).1).map _),
    rectangularLayeredRows_uniqueOppositePartnersAtVertices longRadius innerSimple
      (supportTemplateRows_uniqueOppositePartnersAtVertices keptSimple covered girth unique), ?_⟩
  simp only [rectangularLayeredRows_mass,supportTemplateRows_total_length]
  convert Nat.mul_le_mul_left ((w * Fintype.card (RectangularSupportGroup w (n*t) radius))*n) mass using 1 <;> ring

end Nested

end OnlineReachabilityPreservers
