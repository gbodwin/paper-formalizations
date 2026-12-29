import PathDiscrepancy.Contract

/-! Retain exactly the original sites and the actual crossings. One
incident original edge joins every crossing to the connected grid. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {loc : Node → Site C}
variable {S : Finset Node} {E : Finset Edge} {e f : Edge}

theorem exact_cuts (ψ : ℕ → R) (S : Finset Node) (D : ℕ)
    (E : Finset Edge) (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D) :
    ∃ (C : Finset R) (loc : Node → Site C) (K : Finset (Site C)),
      placed ψ S loc ∧ S.image loc ⊆ K ∧ keepsHits ψ E K ∧
      (∀ x ∈ C, x = 0 ∨ (∃ v ∈ S, (v.1:R) = x) ∨ ∃ e ∈ E, ∃ f ∈ E, ∃ z, hit ψ e f z ∧ z.1 = x) ∧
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
  refine ⟨C,loc,K,old,subset_union_left,keep,?_,?_,?_⟩
  · intro x hx'
    rcases mem_insert.mp hx' with eq|m
    · exact .inl eq
    rcases mem_union.mp m with old'|new'
    · exact .inr (.inl (mem_image.mp old'))
    obtain ⟨z,hz,eq⟩ := mem_image.mp new'
    obtain ⟨e,he,f,hf,h⟩ := (hx z).mp hz
    exact .inr (.inr ⟨e,he,f,hf,z,h,eq⟩)
  · intro u hu
    rcases mem_union.mp hu with m|m
    · exact .inl m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    rw [good z (mem_insert_of_mem (mem_union.mpr (.inr (mem_image_of_mem _ hz))))]
    exact .inr ((hx z).mp hz)
  have cap := crossing_count ψ S D E valid X (fun z => (hx z).mp)
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans cap))


omit [IsStrictOrderedRing R] in
theorem protected_lattice {L m d : ℕ} (h : placed ψ (nodes L m) loc)
    (sub : (nodes L m).image loc ⊆ K) (hits : keepsHits ψ (lattice L m d) K) :
    Protected ψ (lattice L m d) K := by
  refine ⟨hits,?_⟩
  intro e he p mp eq
  obtain ⟨⟨hu,_⟩,hv⟩ := edge_iff.mp he
  obtain ⟨mu,mv,x,y⟩ := h.ends hu hv
  rcases eq with l|r
  · rw [aligned mp mu (l.trans x.symm)]
    exact sub (mem_image_of_mem _ hu)
  rw [aligned mp mv (r.trans y.symm)]
  exact sub (mem_image_of_mem _ hv)

theorem lattice_cuts (ψ : ℕ → R) (L m d : ℕ) :
    ∃ (C : Finset R) (loc : Node → Site C) (K : Finset (Site C)),
      placed ψ (nodes L m) loc ∧ (nodes L m).image loc ⊆ K ∧
      Protected ψ (lattice L m d) K ∧ Plane (lattice L m d) ψ K ∧
      (∀ x ∈ C, 0 ≤ x ∧ x ≤ ((L-1:ℕ):R)) ∧
      (∀ u ∈ K, u ∈ (nodes L m).image loc ∨
        ∃ e ∈ lattice L m d, ∃ f ∈ lattice L m d, hit ψ e f (xy u)) ∧
      K.card ≤ L*m + L*m*(d+1)*((2*d+1)*(d+1)) := by
  obtain ⟨C,loc,K,h,sub,keep,scope,cover,cap⟩ :=
    exact_cuts ψ (nodes L m) d (lattice L m d) (fun _ he => (edge_iff.mp he).1)
  rw [count_nodes] at cap
  refine ⟨C,loc,K,h,sub,protected_lattice h sub keep,plane keep,?_,cover,cap⟩
  intro x hx
  rcases scope x hx with rfl|⟨v,hv,rfl⟩|⟨e,he,f,_,z,hit',rfl⟩
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩
  · exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.le_sub_one_of_lt (mem_nodes.mp hv).1)⟩
  obtain ⟨_,t,_,lt,gt,_,_,rfl,_⟩ := hit'
  have hi : e.1.1 + 1 < L := (mem_nodes.mp (edge_iff.mp he).2).1
  have le : ((e.1.1+1:ℕ):R) ≤ ((L-1:ℕ):R) := Nat.cast_le.mpr (by omega)
  rw [Nat.cast_add,Nat.cast_one] at le
  exact ⟨add_nonneg (Nat.cast_nonneg _) lt.le,(add_le_add_right gt.le _).trans le⟩

end PathDiscrepancy.Grid
