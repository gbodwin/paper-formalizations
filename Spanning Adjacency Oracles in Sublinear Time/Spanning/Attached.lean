import Spanning.Cuts

namespace Spanning.Lower
open Finset
variable {V : Type} [DecidableEq V] {G H K : Graph V} {gate : V} {B : Finset V}

/-- A block embedded in a larger graph, with only one possible attachment
vertex in the block. There can be arbitrary edges entirely outside. -/
structure Attached (G H : Graph V) (B : Finset V) (gate : V) : Prop where
  sub : G ⊆ H
  inside : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ B
  boundary : ∀ e ∈ H, e ∉ G →
    (e.1 ∈ B → e.1 = gate) ∧ (e.2 ∈ B → e.2 = gate)

def retractTo (B : Finset V) (gate u : V) := if u ∈ B then u else gate

theorem Attached.off (a : Attached G H B gate) {e : V × V} (h : e ∈ H) (m : e ∉ G) :
    retractTo B gate e.1 = retractTo B gate e.2 := by
  obtain ⟨p,q⟩ := a.boundary e h m
  have u (v : V) (f : v ∈ B → v = gate) : retractTo B gate v = gate := by
    unfold retractTo
    split
    · exact f (by assumption)
    · rfl
  exact (u _ p).trans (u _ q).symm

theorem Attached.on (a : Attached G H B gate) {e : V × V} (m : e ∈ G) :
    retractTo B gate e.1 = e.1 ∧ retractTo B gate e.2 = e.2 := by
  obtain ⟨u,v⟩ := a.inside e m
  simp [retractTo,u,v]

theorem Attached.preserve (a : Attached G H B gate) (c : V → Bool) :
    cross H (c ∘ retractTo B gate) = cross G c := by
  ext e
  simp only [cross,mem_filter,Function.comp_apply]
  constructor
  · rintro ⟨h,k⟩
    have m : e ∈ G := by
      by_contra g
      exact k (congrArg c (a.off h g))
    rw [(a.on m).1,(a.on m).2] at k
    exact ⟨m,k⟩
  · rintro ⟨m,k⟩
    rw [(a.on m).1,(a.on m).2]
    exact ⟨a.sub m,k⟩

theorem Attached.walk (a : Attached G H B gate) (sub : K ⊆ H)
    {x y : V} (p : Reach K x y) :
    Reach (G ∩ K) (retractTo B gate x) (retractTo B gate y) := by
  obtain ⟨_,w⟩ := p
  induction w with
  | nil => exact .refl _ _
  | @edge u v h =>
    by_cases m : (u,v) ∈ G
    · rw [(a.on m).1,(a.on m).2]
      exact .edge (mem_inter.mpr ⟨m,h⟩)
    · rw [a.off (sub h) m]
      exact .refl _ _
  | rev _ ih => exact ih.symm
  | join _ _ l r => exact l.trans r

theorem Attached.restrict (a : Attached G H B gate) (s : Spans H K) :
    Spans G (G ∩ K) := by
  apply spans_of_edges inter_subset_left
  intro e m
  have w := a.walk s.1 ((s.2 _ _).mp (Reach.edge (a.sub m)))
  rwa [(a.on m).1,(a.on m).2] at w

omit [DecidableEq V] in
theorem rooted_connected (H : Graph V) (root : V)
    (via : ∀ x, x ≠ root → ∃ gate, Reach H x gate ∧
      ((gate,root) ∈ H ∨ (root,gate) ∈ H)) :
    ∀ x y, Reach H x y := by
  have toRoot (x : V) : Reach H x root := by
    by_cases e : x = root
    · exact e ▸ Reach.refl _ _
    obtain ⟨_,p,h|h⟩ := via x e
    · exact p.trans (.edge h)
    · exact p.trans (Reach.edge h).symm
  exact fun x y => (toRoot x).trans (toRoot y).symm

end Spanning.Lower
