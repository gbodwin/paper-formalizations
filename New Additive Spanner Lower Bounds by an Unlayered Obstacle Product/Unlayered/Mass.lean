import Unlayered.Product

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
noncomputable section
open scoped Classical
variable (C : Config)

def localEdge (a : C.Demand) (i j : ℕ) :=
  s(C.localPoint a i j,C.localPoint a i (j+1))

def block (a : C.Demand) (i : ℕ) :=
  (range (len C.hi (C.label a))).image (C.localEdge a i)

def innerEdges (a : C.Demand) :=
  (range (len C.ho a)).biUnion (C.block a)

/-- A copy and the direction of an outgoing edge determine the full outer ray. -/
theorem recover {a b : C.Demand} {i j : ℕ} (hi : i < len C.ho a) (hj : j < len C.ho b)
    (hc : C.loc a i = C.loc b j) (hl : C.label a = C.label b) : a = b ∧ i = j := by
  have he := C.plug.injective hl
  have hd (a : C.Demand) (i : ℕ) (hi : i < len C.ho a) :
      x (C.loc a (i+1)) = x (C.loc a i) + a.2.val.1 ∧
      y (C.loc a (i+1)) = y (C.loc a i) + a.2.val.2 := by
    obtain ⟨h₁,h₂⟩ := coords C.ho a hi.le
    obtain ⟨h₃,h₄⟩ := coords C.ho a (show i+1 ≤ len C.ho a from hi)
    simp only [loc,h₁,h₂,h₃,h₄,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc,and_self]
  have h₁ := hd a i hi
  have h₂ := hd b j hj
  rw [hc,he] at h₁
  have hn := Grid.ext _ _ (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
  apply edge_unique C.ho hi hj
  exact Sym2.eq_iff.mpr (.inl ⟨hc,hn⟩)

theorem local_unique {a b : C.Demand} {i j u v : ℕ}
    (hi : i < len C.ho a) (hj : j < len C.ho b)
    (hu : u < len C.hi (C.label a)) (hv : v < len C.hi (C.label b))
    (h : C.localEdge a i u = C.localEdge b j v) :
    (a = b ∧ i = j) ∧ u = v := by
  have he : C.loc a i = C.loc b j ∧ edge C.hi (C.label a) u = edge C.hi (C.label b) v := by
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · obtain ⟨hx,hy⟩ := Prod.mk.inj (Sum.inl.inj h₁)
      exact ⟨hx,Sym2.eq_iff.mpr (.inl ⟨hy,(Prod.mk.inj (Sum.inl.inj h₂)).2⟩)⟩
    · obtain ⟨hx,hy⟩ := Prod.mk.inj (Sum.inl.inj h₁)
      exact ⟨hx,Sym2.eq_iff.mpr (.inr ⟨hy,(Prod.mk.inj (Sum.inl.inj h₂)).2⟩)⟩
  have hh := edge_unique C.hi hu hv he.2
  exact ⟨C.recover hi hj he.1 hh.1,hh.2⟩

theorem common {a b : C.Demand} {i j : ℕ} (hi : i < len C.ho a) (hj : j < len C.ho b)
    {e : Sym2 C.Node} (ha : e ∈ C.block a i) (hb : e ∈ C.block b j) :
    a = b ∧ i = j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,he⟩ := mem_image.mp hb
  exact (C.local_unique hi hj (mem_range.mp hu) (mem_range.mp hv) he.symm).1

theorem block_disjoint (a : C.Demand) :
    (range (len C.ho a) : Set ℕ).PairwiseDisjoint (C.block a) := by
  intro i hi j hj hne
  exact Finset.disjoint_left.mpr fun _ ha hb => hne
    (C.common (mem_range.mp hi) (mem_range.mp hj) ha hb).2

theorem route_disjoint :
    ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint C.innerEdges := by
  intro a _ b _ hne
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
  exact hne (C.common (mem_range.mp hi) (mem_range.mp hj) ha hb).1

theorem block_card (a : C.Demand) {i : ℕ} (hi : i < len C.ho a) :
    (C.block a i).card = len C.hi (C.label a) := by
  unfold block
  rw [card_image_iff.mpr,card_range]
  intro u hu v hv he
  exact (C.local_unique hi hi (mem_range.mp hu) (mem_range.mp hv) he).2

theorem route_card (a : C.Demand) :
    (C.innerEdges a).card = len C.ho a * len C.hi (C.label a) := by
  rw [innerEdges,card_biUnion (C.block_disjoint a),
    sum_const_nat (fun i hi => C.block_card a (mem_range.mp hi)),card_range]

theorem actual (a : C.Demand) : C.innerEdges a ⊆ edges C.product := by
  intro e he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  rw [edges,mem_edgeFinset,localEdge,mem_edgeSet,product,fromRel_adj]
  exact ⟨C.local_ne a i (mem_range.mp hj),
    .inl ⟨a,i,mem_range.mp hi,.inl ⟨j,mem_range.mp hj,rfl,rfl⟩⟩⟩

def mass := ∑ a : C.Demand, (C.innerEdges a).card

theorem mass_le : C.mass ≤ (edges C.product).card := by
  rw [mass,← card_biUnion C.route_disjoint]
  exact card_le_card (biUnion_subset.mpr (fun a _ => C.actual a))

theorem plug_count : C.outer.card = C.ri/2*(C.ih/2)*C.inner.card := by
  rw [← Fintype.card_coe, Fintype.card_congr C.plug,Grid.count C.hi]

theorem mass_lb : C.demands.card*(C.ow*C.iw) ≤ 4*C.ro*C.ri*C.mass := by
  have hh (a : C.Demand) :
      C.ow*C.iw ≤ 4*C.ro*C.ri*(C.innerEdges a).card := by
    obtain ⟨_,_,_,_,_,_,ho,_⟩ := spec C.ho a
    obtain ⟨_,_,_,_,_,_,hi,_⟩ := spec C.hi (C.label a)
    have ho' : C.ow ≤ 2*len C.ho a * C.ro := by exact_mod_cast ho
    have hi' : C.iw ≤ 2*len C.hi (C.label a) * C.ri := by exact_mod_cast hi
    rw [C.route_card]
    exact (Nat.mul_le_mul ho' hi').trans (by apply le_of_eq; ring)
  have ht := sum_le_sum (s := univ) (fun a _ => hh a)
  rw [← Finset.mul_sum _ _ (4*C.ro*C.ri),sum_const,card_univ,smul_eq_mul] at ht
  rw [demands,card_image_of_injective _ C.pair_injective,card_univ]
  exact ht

theorem density (hm : C.outer.card*C.m ≤ C.iw*C.ih)
    (hr : 0 < C.ro) (hi : 0 < C.ri)
    (er : 2 ∣ C.ro) (eh : 2 ∣ C.oh) (ei : 2 ∣ C.ri) (ej : 2 ∣ C.ih) :
    Fintype.card C.Node * C.inner.card ≤ 128 * C.mass := by
  have h := C.mass_lb
  rw [C.count,C.plug_count] at h
  have e : 16*(C.ro/2*(C.oh/2)*(C.ri/2*(C.ih/2)*C.inner.card)*(C.ow*C.iw)) =
      C.ow*C.oh*(C.iw*C.ih)*C.inner.card*(C.ro*C.ri) := by
    calc
      _ = C.ow*(2*(C.oh/2))*(C.iw*(2*(C.ih/2)))*C.inner.card*
          (2*(C.ro/2)*(2*(C.ri/2))) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' er,Nat.mul_div_cancel' eh,
        Nat.mul_div_cancel' ei,Nat.mul_div_cancel' ej]
  have ht := Nat.mul_le_mul_left 16 h
  rw [e] at ht
  have hs := Nat.mul_le_mul_right C.inner.card (C.size_bounds hm).2
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr hi)
  apply (Nat.mul_le_mul_right _ hs).trans
  linarith only [ht]
end
end Unlayered.Product.Config
