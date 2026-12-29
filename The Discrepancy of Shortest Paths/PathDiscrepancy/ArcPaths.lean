import PathDiscrepancy.OrdinaryRMS
import PathDiscrepancy.Routes

/-! Bidirected realization of positive, simple, all-pairs systems.
Arc weights and the incidence rows are transported through inverse list maps. -/
namespace PathDiscrepancy.Directed
open Finset Ordered
variable {V R : Type*} [Fintype V] {a : V → V → Prop} {x y : V}

noncomputable def oriented (a : V → V → Prop) : Finset (Arc V) := by
  classical
  exact univ.filter (fun e => a e.1 e.2)

theorem arc_iff {e : Arc V} : e ∈ oriented a ↔ a e.1 e.2 := by
  classical
  simp [oriented]

theorem to_arcs {p : List V} (h : route a x y p) :
    Walk (oriented a) x (pairs p) y ∧ vertices (pairs p) y = p := by
  induction p using List.twoStepInduction generalizing x with
  | nil => simp [route] at h
  | singleton u =>
    have e : u = x := Option.some.inj h.1
    have f : u = y := Option.some.inj h.2.1
    subst x y
    exact ⟨.nil _,rfl⟩
  | cons_cons u v p _ ih =>
    have e : u = x := Option.some.inj h.1
    subst x
    obtain ⟨uv,rest⟩ := List.isChain_cons_cons.mp h.2.2
    obtain ⟨t,s⟩ := ih v (x := v) ⟨rfl,by simpa using h.2.1,rest⟩
    exact ⟨.cons (arc_iff.mpr uv) t,congrArg (List.cons u) s⟩

theorem from_arcs {q : List (Arc V)} (h : Walk (oriented a) x q y) :
    route a x y (vertices q y) ∧ pairs (vertices q y) = q := by
  induction h with
  | nil => exact ⟨⟨rfl,rfl,.singleton _⟩,rfl⟩
  | @cons i j k p e t ih =>
    obtain ⟨s,eq⟩ := t.head
    change route a i k (i :: vertices p k) ∧ pairs (i :: vertices p k) = _
    rw [eq] at ih ⊢
    refine ⟨⟨rfl,by simpa using ih.1.2.1,
      List.isChain_cons_cons.mpr ⟨arc_iff.mp e,ih.1.2.2⟩⟩,?_⟩
    rw [pairs,ih.2]

variable [CommRing R] {w : V → V → R}

omit [Fintype V] in
theorem pair_cost (w : V → V → R) (p : List V) :
    cost (fun e => w e.1 e.2) (pairs p) = Ordered.cost w p := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y p _ ih =>
    rw [Ordered.cost,pairs]
    simpa only [cost,List.map_cons,List.sum_cons] using congrArg (w x y + ·) (ih y)

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem shortest_arcs {p : List V} (pos : ∀ u v, a u v → 0 < w u v)
    (h : uniqueSimple a w x y p) :
    UniqueShortest (oriented a) (fun e => w e.1 e.2) x (pairs p) y := by
  obtain ⟨t,s⟩ := to_arcs h.1
  have strict (q : List (Arc V)) (hq : Walk (oriented a) x q y) (ne : q ≠ pairs p) :
      cost (fun e => w e.1 e.2) (pairs p) < cost (fun e => w e.1 e.2) q := by
    obtain ⟨g,e⟩ := from_arcs hq
    have dif : vertices q y ≠ p := fun b => ne (e.symm.trans (congrArg pairs b))
    rw [pair_cost,← e,pair_cost]
    exact (geodesic pos h).strict x y h.1.1 h.1.2.1 _ g dif
  refine ⟨t,by rw [s]; exact h.2.1,?_,?_⟩
  · intro q hq
    by_cases eq : q = pairs p
    · rw [eq]
    exact (strict q hq eq).le
  exact fun q hq _ eq => Classical.byContradiction fun ne => (strict q hq ne).ne eq.symm

end PathDiscrepancy.Directed
