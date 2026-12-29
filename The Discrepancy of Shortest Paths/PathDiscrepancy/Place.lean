import PathDiscrepancy.Straight
import PathDiscrepancy.Subdivide

/-! The compressed vertex set consists of original shifted lattice points
and distinct crossings. All auxiliary points at other cuts are suppressed. -/
namespace PathDiscrepancy.Grid
open Finset
abbrev Node := ℕ × ℕ
def target (e : Edge) : Node := (e.1.1+1,e.1.2 + e.2)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {S : Finset Node}
variable {K : Finset (Site C)} {loc : Node → Site C}

def anchor (ψ : ℕ → R) (v : Node) : R × R := (v.1,v.2 + ψ v.1)
def placed (ψ : ℕ → R) (S : Finset Node) (loc : Node → Site C) :=
  ∀ v ∈ S, xy (loc v) = anchor ψ v

theorem placed.inj (h : placed ψ S loc) : Set.InjOn loc S := by
  intro x hx y hy eq
  have same := (h x hx).symm.trans ((congrArg xy eq).trans (h y hy))
  have fst : x.1 = y.1 := Nat.cast_injective (show (x.1:R) = y.1 from congrArg (@Prod.fst R R) same)
  have snd : (x.2:R) + ψ x.1 = (y.2:R) + ψ y.1 := congrArg (@Prod.snd R R) same
  rw [fst] at snd
  exact Prod.ext fst (Nat.cast_injective (add_right_cancel snd))

omit [IsStrictOrderedRing R] in
theorem placed.integral (h : placed ψ S loc) : Grid.integral (S.image loc) := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact ⟨v.1,congrArg (@Prod.fst R R) (h v hv)⟩

theorem make_drawing (ψ : ℕ → R) (S : Finset Node) (D : ℕ)
    (E : Finset Edge) (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D) :
    ∃ (C : Finset R) (loc : Node → Site C) (K : Finset (Site C)),
      placed ψ S loc ∧ S.image loc ⊆ K ∧ Plane E ψ K ∧
      K.card ≤ S.card + S.card * (D+1) * ((2*D+1)*(D+1)) := by
  classical
  obtain ⟨X,hx⟩ := crossing_set ψ E
  let C : Finset R := insert 0 ((S.image (fun v => (v.1:R))) ∪ X.image Prod.fst)
  have zero : (0:R) ∈ C := mem_insert_self _ _
  let site := fun z : R × R =>
    ((if h : z.1 ∈ C then ⟨z.1,h⟩ else ⟨0,zero⟩ : C),z.2)
  have good : ∀ z : R × R, z.1 ∈ C → xy (site z) = z := by
    intro z hz
    simp [site,xy,hz]
  let loc := fun v => site (anchor ψ v)
  let K := S.image loc ∪ X.image site
  have old : placed ψ S loc := by
    intro v hv
    apply good
    exact mem_insert_of_mem (mem_union.mpr (.inl (mem_image_of_mem _ hv)))
  have keep : keepsHits ψ E K := by
    intro e he f hf z hz
    have m := (hx z).mpr ⟨e,he,f,hf,hz⟩
    exact ⟨site z,mem_union.mpr (.inr (mem_image_of_mem _ m)),
      good z (mem_insert_of_mem (mem_union.mpr (.inr (mem_image_of_mem _ m))))⟩
  refine ⟨C,loc,K,old,subset_union_left,plane keep,?_⟩
  have cap := crossing_count ψ S D E valid X (fun z => (hx z).mp)
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans cap))

/-- Explicit lattice source traversal. The direction b is fixed for the
whole path. Only comparisons on the original edges are needed here. -/
def step (S : Finset Node) (E : Finset Edge) (ψ : ℕ → R) (b : R) (u v : Node) :=
  u ∈ S ∧ v ∈ S ∧ ∃ e ∈ E, u = e.1 ∧ v = target e ∧ best E ψ b e

omit [IsStrictOrderedRing R] in
theorem placed.step {b : R} (h : placed ψ S loc) {u v : Node} (a : Grid.step S E ψ b u v) :
    sourceStep (S.image loc) E ψ b (loc u) (loc v) := by
  obtain ⟨hu,hv,e,he,rfl,rfl,opt⟩ := a
  have x : (loc e.1).1.val = (e.1.1:R) := congrArg (@Prod.fst R R) (h _ hu)
  have y : (loc (target e)).1.val = (e.1.1:R)+1 := by
    have z : (loc (target e)).1.val = ((e.1.1+1:ℕ):R) := congrArg (@Prod.fst R R) (h _ hv)
    simpa using z
  have left : (loc e.1).2 = e.1.2 + ψ e.1.1 := congrArg (@Prod.snd R R) (h _ hu)
  have right : (loc (target e)).2 = ((e.1.2+e.2:ℕ):R) + ψ (e.1.1+1) :=
    congrArg (@Prod.snd R R) (h _ hv)
  refine ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hv,e,he,opt,?_,?_,x,y⟩
  · refine Prod.ext rfl ?_
    simp [mark,left,x]
  · refine Prod.ext rfl ?_
    simp only [mark,y,right,grade,Nat.cast_add]
    ring

end PathDiscrepancy.Grid
