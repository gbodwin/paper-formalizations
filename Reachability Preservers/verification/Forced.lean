import Unroll

/- Count the actual construction in Section 4.2. We retain the access arcs
in the forced-edge count and use only the grid contribution in the estimate. -/
namespace ReachabilityPreservers.Torus
open Finset
noncomputable section
variable {h w l r i j : ℕ} {C : Finset Vec} {p q : Label} {H : Graph Node}

def requests (D : Partition h w r C) (l : ℕ) :=
  (paths h w C).image fun p => (src (D.owner p), grid (finish h w l p) l)

def sources (D : Partition h w r C) := D.centers.image src

def vertices (D : Partition h w r C) (l : ℕ) :=
  sources D ∪ (torus h w ×ˢ range (l+1)).image (fun z => grid z.1 z.2)

theorem Data.positive (a : Data h w l r C) :
    0 < h ∧ 0 < w ∧ r < h ∧ r < w := by
  have b := a.gap
  have e := a.shape
  have z : r ≤ l*r := Nat.le_mul_of_pos_left _ a.layers
  rw [mul_assoc] at b
  omega

theorem move_inj (a : Data h w l r C) {v c d : Vec} (x : c ∈ C) (y : d ∈ C)
    (e : move h w v c = move h w v d) : c = d := by
  obtain ⟨_,_,b,f⟩ := a.positive
  have u := (a.vectors _ x).box
  have z := (a.vectors _ y).box
  have m := congrArg Prod.fst e
  have n := congrArg Prod.snd e
  simp only [move,wrap,plus] at m n
  exact Prod.ext (add_left_cancel (nowrap m (by omega) (by omega)))
    (add_left_cancel (nowrap n (by omega) (by omega)))

theorem walk_sub {A B : Graph Node} (s : A ⊆ B) {x y : Node} {L : List Node}
    (e : Walk A x L y) : Walk B x L y := by
  induction L generalizing x with
  | nil => exact e
  | cons v vs ih =>
    rw [Walk] at e
    exact ⟨s e.1,ih e.2⟩

theorem finish_zero (m : p ∈ paths h w C) : finish h w 0 p = p.1 := by
  simp [finish,move,displacement,plus,canonical (mem_product.mp m).1]

theorem walk_forces {x : Node} {k : ℕ}
    (u : Walk H (grid (finish h w j p) j)
      (follow h w (finish h w j p) j (List.replicate k p.2)) x)
    (lo : j ≤ i) (hi : i < j+k) : criticalArc h w p i ∈ H := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ,follow,Walk,← finish_step] at u
    rcases Nat.eq_or_lt_of_le lo with rfl|g
    · exact u.1
    · exact ih u.2 g (by omega)

variable (D : Partition h w r C)

theorem request_count (a : Data h w l r C) :
    (requests D l).card = h*w*C.card := by
  rw [← paths_card]
  apply card_image_of_injOn
  intro p m q n e
  simp only [src,grid,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at e
  exact (rigidity a m n (D.similar a m n e.1) (repeats l (mem_product.mp n).2)
    (List.length_replicate ..) e.2.1.symm).1

theorem source_count : (sources D).card = D.centers.card :=
  card_image_of_injective _ (fun _ _ e => Sum.inl.inj e)

theorem vertex_count (l : ℕ) :
    (vertices D l).card = D.centers.card + h*w*(l+1) := by
  unfold vertices
  rw [card_union_of_disjoint,source_count,card_image_of_injective,card_product,card_range,
    torus,card_product,coord_size,coord_size]
  · intro x y e
    exact Sum.inr.inj e
  · refine disjoint_left.mpr ?_
    intro v m n
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,_,e⟩ := mem_image.mp n
    contradiction

theorem edge_count (a : Data h w l r C) :
    (edges D l).card = h*w*C.card*(l+1) := by
  unfold edges
  rw [card_union_of_disjoint,card_image_of_injOn,card_image_of_injOn,
    card_product,card_range,paths_card]
  · ring
  · intro x m y n e
    rcases x with ⟨⟨v,c⟩,i⟩
    rcases y with ⟨⟨u,d⟩,j⟩
    simp only [grid,Prod.mk.injEq,Sum.inr.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,g,_⟩ := e
    have eq := move_inj a (mem_product.mp (mem_product.mp m).1).2
      (mem_product.mp (mem_product.mp n).1).2 g
    change c = d at eq
    rw [eq]
  · intro x m y n e
    simp only [grid,src,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq] at e
    exact Prod.ext e.2.1 (D.similar a m n e.1).1
  · refine disjoint_left.mpr ?_
    intro z m n
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,_,e⟩ := mem_image.mp n
    simp [grid,src] at e

theorem retained (a : Data h w l r C) (m : p ∈ paths h w C)
    (e : Preserves (edges D l) H (requests D l)) :
    (src (D.owner p),grid p.1 0) ∈ H ∧ ∀ i < l, criticalArc h w p i ∈ H := by
  have t := (lemma_five D a m (extended h w l p)).mpr rfl
  have u := e.2 (src (D.owner p),grid (finish h w l p) l)
    (mem_image_of_mem _ m) ((walk_iff _ _ _).mpr ⟨_,t⟩)
  obtain ⟨L,z⟩ := (walk_iff _ _ _).mp u
  have d := (lemma_five D a m L).mp (walk_sub e.1 z)
  rw [d,extended,Walk] at z
  refine ⟨z.1,fun i g => walk_forces (j := 0) (k := l) (x := grid (finish h w l p) l)
    ?_ (Nat.zero_le _) (by omega)⟩
  rw [finish_zero m]
  exact z.2

theorem forced (a : Data h w l r C) (e : Preserves (edges D l) H (requests D l)) :
    H = edges D l := by
  apply Subset.antisymm e.1
  rw [all_grid_edges D a]
  intro z m
  rcases mem_union.mp m with b|b
  · obtain ⟨p,n,rfl⟩ := mem_image.mp b
    exact (retained D a n e).1
  · obtain ⟨⟨p,i⟩,n,rfl⟩ := mem_image.mp b
    exact (retained D a (mem_product.mp n).1 e).2 i (mem_range.mp (mem_product.mp n).2)

theorem grid_in {v : Vec} (m : v ∈ torus h w) (i : ℕ) (t : i ≤ l) :
    grid v i ∈ vertices D l :=
  mem_union_right _ (mem_image.mpr ⟨(v,i),mem_product.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le t)⟩,rfl⟩)

theorem origin (m : p ∈ paths h w C) : src (D.owner p) ∈ sources D :=
  mem_image_of_mem _ (D.maps _ m)

theorem edges_in (a : Data h w l r C) :
    edges D l ⊆ vertices D l ×ˢ vertices D l := by
  intro z m
  rcases mem_union.mp m with b|b
  · obtain ⟨p,n,rfl⟩ := mem_image.mp b
    exact mem_product.mpr ⟨mem_union_left _ (origin D n),
      grid_in D (mem_product.mp n).1 _ (Nat.zero_le _)⟩
  · obtain ⟨⟨p,i⟩,n,rfl⟩ := mem_image.mp b
    have hi : i < l := mem_range.mp (mem_product.mp n).2
    exact mem_product.mpr ⟨grid_in D (mem_product.mp (mem_product.mp n).1).1 _ hi.le,
      grid_in D (wrapped a.positive.1 a.positive.2.1 _) _ hi⟩

theorem pairs_in (a : Data h w l r C) :
    requests D l ⊆ sources D ×ˢ vertices D l := by
  intro z m
  obtain ⟨p,n,rfl⟩ := mem_image.mp m
  exact mem_product.mpr ⟨origin D n,grid_in D (wrapped a.positive.1 a.positive.2.1 _) _ le_rfl⟩

/-- Relabel the finite vertex support, then add isolated vertices, allowed
sources and arbitrary distinct new requests up to the stated capacities. -/
theorem transfer {U S : Finset Node} {G P : Graph Node} {n p s m : ℕ}
    (un : U.card ≤ n) (su : S ⊆ U) (ss : S.card ≤ s) (sn : s ≤ n)
    (g : G ⊆ U ×ˢ U) (pairs : P ⊆ S ×ˢ U) (pp : P.card ≤ p) (cap : p ≤ s*n)
    (lb : ∀ H, Preserves G H P → m ≤ H.card) : Parabola.Lower n p s m := by
  let f := fun v : Node => ((Encodable.encode v,0,0) : Parabola.Point)
  have inj : Function.Injective f := by
    intro x y e
    exact Encodable.encode_injective (Prod.mk.inj e).1
  let b := Function.invFun f
  have inv (x) : b (f x) = x := Function.leftInverse_invFun inj x
  refine Parabola.pad (U := U.image f) (S := S.image f) (G := rename f G) (P := rename f P)
    (card_image_le.trans un) (image_subset_image su) (card_image_le.trans ss) sn ?_ ?_
    (card_image_le.trans pp) cap ?_
  · intro z m
    obtain ⟨u,v,rfl⟩ := mem_image.mp m
    obtain ⟨x,y⟩ := mem_product.mp (g v)
    exact mem_product.mpr ⟨mem_image_of_mem _ x,mem_image_of_mem _ y⟩
  · intro z m
    obtain ⟨u,v,rfl⟩ := mem_image.mp m
    obtain ⟨x,y⟩ := mem_product.mp (pairs v)
    exact mem_product.mpr ⟨mem_image_of_mem _ x,mem_image_of_mem _ y⟩
  · intro A t
    apply le_trans _ (card_image_le : (rename b A).card ≤ _)
    apply lb
    constructor
    · intro z m
      obtain ⟨a,u,rfl⟩ := mem_image.mp m
      obtain ⟨y,v,rfl⟩ := mem_image.mp (t.1 u)
      simpa only [inv,Prod.mk.eta] using v
    · intro z m e
      have r := t.2 (f z.1,f z.2) (mem_image_of_mem _ m) (rename_reach f e)
      have w := rename_reach b r
      change Reach _ (b (f z.1)) (b (f z.2)) at w
      rwa [inv,inv] at w

theorem sources_le (a : Data h w l r C) :
    D.centers.card ≤ 8*h*r*C.card := by
  apply Nat.le_of_mul_le_mul_right _ a.positive.2.1
  apply (D.count a).trans
  rw [paths_card]
  exact le_of_eq (by ring)

theorem construction {n p s : ℕ} (a : Data h w l r C)
    (budget : 8*h*r*C.card + h*w*(l+1) ≤ n) (ss : 8*h*r*C.card ≤ s)
    (pp : h*w*C.card ≤ p) (sn : s ≤ n) (cap : p ≤ s*n) :
    Parabola.Lower n p s (h*w*C.card*(l+1)) := by
  obtain ⟨B,_⟩ := lemma_four a
  have t := sources_le B a
  refine transfer (U := vertices B l) (S := sources B)
    (by rw [vertex_count];exact (Nat.add_le_add_right t _).trans budget)
    subset_union_left (by rw [source_count];exact t.trans ss) sn
    (edges_in B a) (pairs_in B a) (by rw [request_count B a];exact pp) cap ?_
  intro H e
  rw [forced B a e,edge_count B a]

end
end ReachabilityPreservers.Torus
