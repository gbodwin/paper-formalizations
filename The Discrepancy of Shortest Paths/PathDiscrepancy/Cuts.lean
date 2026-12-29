import PathDiscrepancy.Crossings

/-! Proposition 6.3, subdivision step. Take one vertical line through every
crossing point. Coincident crossing points are a single vertex. -/
namespace PathDiscrepancy.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem crossing_set (ψ : ℕ → R) (E : Finset Edge) :
    ∃ X : Finset (R × R), ∀ z, z ∈ X ↔ ∃ e ∈ E, ∃ f ∈ E, hit ψ e f z := by
  classical
  let choosePoint := fun p : Edge × Edge =>
    if h : ∃ z, hit ψ p.1 p.2 z then h.choose else (0,0)
  let B := (E ×ˢ E).filter fun p => ∃ z, hit ψ p.1 p.2 z
  refine ⟨B.image choosePoint,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨⟨e,f⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨m,h⟩ := mem_filter.mp hp
    obtain ⟨he,hf⟩ := mem_product.mp m
    exact ⟨e,he,f,hf,by simpa only [choosePoint,h,↓reduceDIte] using h.choose_spec⟩
  · rintro ⟨e,he,f,hf,hz⟩
    have h : ∃ z, hit ψ e f z := ⟨z,hz⟩
    refine mem_image.mpr ⟨(e,f),mem_filter.mpr ⟨mem_product.mpr ⟨he,hf⟩,h⟩,?_⟩
    simpa only [choosePoint,h,↓reduceDIte] using one_crossing h.choose_spec hz

/-- All endpoints are on cuts. Each authorized piece has no cut in its
open horizontal extent. The parameters are measured along its original edge. -/
structure Piece (C : Finset R) (e : Edge) (t u : R) : Prop where
  start : 0 ≤ t
  finish : u ≤ 1
  order : t < u
  left : (e.1.1 : R) + t ∈ C
  right : (e.1.1 : R) + u ∈ C
  gap : ∀ r, t < r → r < u → (e.1.1 : R) + r ∉ C

variable {C : Finset R} {e f : Edge} {t u v w r s : R}

omit [IsStrictOrderedRing R] in
theorem same_piece (p : Piece C e t u) (q : Piece C e v w)
    (i : t < r ∧ r < u) (j : v < r ∧ r < w) : t = v ∧ u = w := by
  constructor
  · apply le_antisymm
    · exact le_of_not_gt fun h => q.gap t h (i.1.trans j.2) p.left
    · exact le_of_not_gt fun h => p.gap v h (j.1.trans i.2) q.left
  · apply le_antisymm
    · exact le_of_not_gt fun h => p.gap w (i.1.trans j.2) h q.right
    · exact le_of_not_gt fun h => q.gap u (j.1.trans i.2) h p.right

omit [IsStrictOrderedRing R] in
theorem no_vertex (ψ : ℕ → R) (p : Piece C e t u) (i : t < r ∧ r < u)
    (z : R × R) (hz : z.1 ∈ C) : point ψ e r ≠ z := by
  intro eq
  subst z
  exact p.gap r i.1 i.2 hz

omit [IsStrictOrderedRing R] in
theorem no_interior_meeting (ψ : ℕ → R) (E : Finset Edge)
    (cuts : ∀ e ∈ E, ∀ f ∈ E, ∀ z, hit ψ e f z → z.1 ∈ C)
    (he : e ∈ E) (hf : f ∈ E) (p : Piece C e t u) (q : Piece C f v w)
    (i : t < r ∧ r < u) (j : v < s ∧ s < w) (eq : point ψ e r = point ψ f s) :
    e = f ∧ t = v ∧ u = w := by
  by_cases ne : e = f
  · subst f
    have h : (e.1.1 : R) + r = e.1.1 + s := congrArg Prod.fst eq
    have er := add_left_cancel h
    subst s
    exact ⟨rfl,same_piece p q i j⟩
  · have hit' : hit ψ e f (point ψ e r) :=
      ⟨ne,r,s,p.start.trans_lt i.1,i.2.trans_le p.finish,
        q.start.trans_lt j.1,j.2.trans_le q.finish,rfl,eq.symm⟩
    exact (p.gap r i.1 i.2 (cuts e he f hf _ hit')).elim

theorem subdivision (ψ : ℕ → R) (S : Finset (ℕ × ℕ)) (D : ℕ)
    (E : Finset Edge) (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D) :
    ∃ (X : Finset (R × R)) (C : Finset R),
      (∀ z, z ∈ X ↔ ∃ e ∈ E, ∃ f ∈ E, hit ψ e f z) ∧
      X.card ≤ S.card * (D+1) * ((2*D+1)*(D+1)) ∧
      (∀ e ∈ E, (e.1.1 : R) ∈ C ∧ (e.1.1 : R) + 1 ∈ C) ∧
      (∀ z ∈ X, z.1 ∈ C) ∧
      (∀ e ∈ E, ∀ f ∈ E, ∀ t u v w r s : R, Piece C e t u → Piece C f v w →
        t < r ∧ r < u → v < s ∧ s < w → point ψ e r = point ψ f s →
        e = f ∧ t = v ∧ u = w) := by
  classical
  obtain ⟨X,hx⟩ := crossing_set ψ E
  let C := X.image Prod.fst ∪
    (E.image (fun e => (e.1.1:R)) ∪ E.image (fun e => (e.1.1:R)+1))
  have cuts : ∀ z ∈ X, z.1 ∈ C := fun z hz =>
    mem_union.mpr (.inl (mem_image_of_mem Prod.fst hz))
  refine ⟨X,C,hx,crossing_count ψ S D E valid X (fun z => (hx z).mp),?_,cuts,?_⟩
  · intro e he
    exact ⟨mem_union.mpr (.inr (mem_union.mpr (.inl (mem_image_of_mem _ he)))),
      mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image_of_mem _ he))))⟩
  intro e he f hf t u v w r s
  exact no_interior_meeting ψ E
    (fun i hi j hj z h => cuts z ((hx z).mpr ⟨i,hi,j,hj,h⟩)) he hf

end PathDiscrepancy.Grid
