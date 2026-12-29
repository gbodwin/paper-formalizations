import PathDiscrepancy.Seams
/-! Ordered splitting preserves planarity for the constructed witnesses.
Every open connector point projects into the old open segment. Internal
edges project to their old vertex. These two kinds of images are disjoint. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {E : Finset Edge} {ψ : ℕ → R}

omit [IsStrictOrderedRing R] in
theorem vertex_point (u : K × Bool) : (project C (wall u) 0,ordinate u) = xy u.1.val := by
  simp [project,mix,wall_site,ordinate,xy]

theorem Plane.clear_split (p : Plane E ψ K) (u v : K × Bool) (e : Seam E ψ K u v)
    (w : K × Bool) (h : openArc (wall u) (wall v) (wall w) (0:R)) :
    sample (track u v) (wall w) 0 ≠ ordinate w := by
  intro eq
  cases e with
  | horizontal x =>
    simp [openArc,wall] at h
    omega
  | crossing x y k =>
    have hit := connector_point x y h
    rw [eq,vertex_point] at hit
    exact p.clear _ _ ((forward_link x y).mp k) _ w.1.property hit

theorem Plane.split_interiors (p : Plane E ψ K) (u v s z : K × Bool)
    (e : Seam E ψ K u v) (d : Seam E ψ K s z) (j : ℕ) (t : R)
    (a : openArc (wall u) (wall v) j t) (b : openArc (wall s) (wall z) j t)
    (eq : sample (track u v) j t = sample (track s z) j t) :
    u = s ∧ v = z := by
  cases e with
  | horizontal x =>
    have hx := (horizontal_point x a).2
    rw [eq] at hx
    cases d with
    | horizontal y =>
      have same : x = y := Subtype.ext (p.injective (hx.symm.trans (horizontal_point y b).2))
      subst y
      exact ⟨rfl,rfl⟩
    | crossing y w k =>
      have m := connector_point y w b
      rw [hx] at m
      exact (p.clear _ _ ((forward_link y w).mp k) _ x.property m).elim
  | crossing x y k =>
    have hx := connector_point x y a
    rw [eq] at hx
    cases d with
    | horizontal w =>
      rw [(horizontal_point w b).2] at hx
      exact (p.clear _ _ ((forward_link x y).mp k) _ w.property hx).elim
    | crossing w r g =>
      obtain ⟨l,m⟩ := p.disjoint _ _ _ _ ((forward_link x y).mp k)
        ((forward_link w r).mp g) _ hx (connector_point w r b)
      rw [show x = w from Subtype.ext l,show y = r from Subtype.ext m]
      exact ⟨rfl,rfl⟩

def DrawnSplit (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C)) : Prop :=
  (∀ u v, graph (links E ψ K) (index K) u v ↔ Seam E ψ K u v ∨ Seam E ψ K v u) ∧
  Polygonal (Seam E ψ K) wall ordinate track

theorem Plane.split (p : Plane E ψ K) : DrawnSplit E ψ K :=
  ⟨seam_iff,wall_inj,track_ends,p.clear_split,p.split_interiors⟩

end PathDiscrepancy.Grid
