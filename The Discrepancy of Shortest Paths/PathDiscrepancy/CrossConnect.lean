import PathDiscrepancy.GridConnect

/-! Retain exactly the original sites and the actual crossings. One
incident original edge joins every crossing to the connected grid. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {loc : Node → Site C}
variable {S : Finset Node} {E : Finset Edge} {e f : Edge}

theorem exact_sites (ψ : ℕ → R) (S : Finset Node) (D : ℕ)
    (E : Finset Edge) (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D) :
    ∃ (C : Finset R) (loc : Node → Site C) (K : Finset (Site C)),
      placed ψ S loc ∧ S.image loc ⊆ K ∧ Plane E ψ K ∧
      (∀ u ∈ K, u ∈ S.image loc ∨ ∃ e ∈ E, ∃ f ∈ E, hit ψ e f (xy u)) ∧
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
  refine ⟨C,loc,K,old,subset_union_left,plane keep,?_,?_⟩
  · intro u hu
    rcases mem_union.mp hu with m|m
    · exact .inl m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    rw [good z (mem_insert_of_mem (mem_union.mpr (.inr (mem_image_of_mem _ hz))))]
    exact .inr ((hx z).mp hz)
  have cap := crossing_count ψ S D E valid X (fun z => (hx z).mp)
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans cap))


theorem placed.cross (h : placed ψ S loc) (sub : S.image loc ⊆ K)
    (he : e ∈ E) (hu : e.1 ∈ S) (hv : target e ∈ S)
    (u : Site C) (mem : u ∈ K) (cross : hit ψ e f (xy u)) :
    Reach (compressed E ψ K) (loc e.1) u := by
  obtain ⟨mp,_,x,_⟩ := h.ends hu hv
  obtain ⟨_,t,_,lo,hi,_,_,eq,_⟩ := cross
  have left : (e.1.1:R) + t = u.1.val := congrArg (@Prod.fst R R) eq
  have right : (point ψ e t).2 = u.2 := congrArg (@Prod.snd R R) eq
  have mq : u = mark ψ e u.1 := by
    refine Prod.ext rfl ?_
    simp only [mark,← left,← right,point,grade]
    ring
  exact Grid.link he (sub (mem_image_of_mem _ hu)) mem mp mq
    (by simp [inside,x,← left,lo,hi.le])

theorem lattice_drawing (ψ : ℕ → R) (L m D : ℕ) (layers : 1 < L) (unit : 1 ≤ D) :
    ∃ (C : Finset R) (loc : Node → Site C) (K : Finset (Site C)),
      placed ψ (nodes L m) loc ∧ (nodes L m).image loc ⊆ K ∧
      Plane (lattice L m D) ψ K ∧
      K.card ≤ L*m + L*m*(D+1)*((2*D+1)*(D+1)) ∧
      ∀ u ∈ K, ∀ v ∈ K, Reach (compressed (lattice L m D) ψ K) u v := by
  have valid : ∀ e ∈ lattice L m D, e.1 ∈ nodes L m ∧ e.2 ≤ D :=
    fun _ he => (edge_iff.mp he).1
  obtain ⟨C,loc,K,h,sub,plane,cover,size⟩ := exact_sites ψ _ D _ valid
  rw [count_nodes] at size
  refine ⟨C,loc,K,h,sub,plane,size,?_⟩
  have all : ∀ u ∈ K, Reach (compressed (lattice L m D) ψ K) (loc (0,0)) u := by
    intro u hu
    rcases cover u hu with a|⟨e,he,f,_,cross⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp a
      exact h.originals sub layers unit v hv
    obtain ⟨⟨hs,_⟩,ht⟩ := edge_iff.mp he
    exact (h.originals sub layers unit _ hs).trans (h.cross sub he hs ht u hu cross)
  exact fun u hu v hv => ((all u hu).turn undirected).trans (all v hv)

end PathDiscrepancy.Grid
