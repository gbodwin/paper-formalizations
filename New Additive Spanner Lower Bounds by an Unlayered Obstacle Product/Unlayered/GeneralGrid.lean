import Unlayered.Arbitrary
import Unlayered.BaseCounts

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

def location : C.Node → C.O
  | .inl (o,_) => o
  | .inr ((o,_),_) => o

theorem project_part (hm : C.m = 0) {a : C.Demand} {i : ℕ} {e : Sym2 C.Node}
    (he : e ∈ C.part a i) : Sym2.map C.location e = s(C.loc a i,C.loc a i) ∨
    Sym2.map C.location e = edge C.ho a i := by
  rcases mem_union.mp he with h|h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact .inl rfl
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    have hj' : j = 0 := by omega
    right
    rw [hj',link,slot,slot,dite_eq_right (show ¬0 < C.m by omega)]
    rfl

theorem disjoint_any : ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint
      (fun b => (C.originalPath b).edges.toFinset) := by
  by_cases hm : 0 < C.m
  · exact C.original_disjoint hm
  have hz : C.m = 0 := by omega
  intro a _ b _ hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (C.live_edge a (List.mem_toFinset.mp he))
  obtain ⟨j,hj,k⟩ := mem_biUnion.mp (C.live_edge b (List.mem_toFinset.mp hf))
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have aux (a : C.Demand) (i : ℕ) (h : Sym2.map Subtype.val e ∈ C.part a i)
      (hp : Sym2.map C.location (Sym2.map Subtype.val e) = s(C.loc a i,C.loc a i))
      (ht : i < len C.ho a) : Sym2.map Subtype.val e ∈ C.block a i := by
    rcases mem_union.mp h with hh|hh
    · exact hh
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hh
    have := mem_range.mp hj
    rw [← hj',show j = 0 by omega,link,slot,slot,
      dite_eq_right (show ¬ 0 < C.m by omega)] at hp
    change s(C.loc a i,C.loc a (i+1)) = _ at hp
    exact (C.loc_ne ht ((Sym2.eq_iff.mp hp).elim (fun z => z.2.symm) (fun z => z.2.symm))).elim
  have neq {x y z : C.O} (hxy : x ≠ y) (he : s(x,y) = s(z,z)) : False := by
    rcases Sym2.eq_iff.mp he with h|h <;> exact hxy (h.1.trans h.2.symm)
  rcases C.project_part hz h with ha|ha <;> rcases C.project_part hz k with hb|hb
  · exact hne (C.common hi' hj' (aux a i h ha hi') (aux b j k hb hj')).1
  · exact neq (C.loc_ne hj') (hb.symm.trans ha)
  · exact neq (C.loc_ne hi') (ha.symm.trans hb)
  · exact hne (edge_unique C.ho hi' hj' (ha.symm.trans hb)).1

theorem general_density (hv : C.outer.card*C.m ≤ C.iw*C.ih)
    (hr : 2 ≤ C.ro) (hi : 2 ≤ C.ri) (ho : 2 ≤ C.oh) (hh : 2 ≤ C.ih) :
    Fintype.card C.Live * C.inner.card ≤ 648*(edges C.original).card := by
  have hs := C.mass_lb
  rw [C.count,C.plug_count] at hs
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (floor_bound _ hr).1 (floor_bound _ ho).1)
    (Nat.mul_le_mul (floor_bound _ hi).1 (floor_bound _ hh).1)
  have h₂ := Nat.mul_le_mul_right (C.inner.card*(C.ow*C.iw)) h₁
  have h₃ := Nat.mul_le_mul_right (C.inner.card*(C.ro*C.ri))
    (C.live_bounds.2.trans (C.size_bounds hv).2)
  rw [C.original_count]
  have he : (edges C.product).card ≤ (edges C.full).card :=
    card_le_card (edgeFinset_mono C.sub_full)
  apply le_trans _ (Nat.mul_le_mul_left 648 (C.mass_le.trans he))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0 < C.ro by omega)
    (show 0 < C.ri by omega))
  linarith only [h₂,h₃,hs]

theorem general_length (hv : C.outer.card*(C.m+1) ≤ C.iw*C.ih)
    (hi : 2 ≤ C.ri) (hh : 2 ≤ C.ih) (a : C.Demand) :
    C.ow*C.iw ≤ 4*(C.ro*C.ri)*(C.originalPath a).length ∧
    C.ro*C.ri*(C.originalPath a).length ≤ 22*(C.ow*C.iw) := by
  have hc : 0 < C.inner.card := card_pos.mpr ⟨_,(C.label a).2.property⟩
  have hz : C.ri*(C.m+1) ≤ 9*C.iw := by
    rw [C.plug_count] at hv
    have ht := Nat.mul_le_mul_right (C.m+1) ((Nat.mul_le_mul (floor_bound _ hi).1
      (floor_bound _ hh).1).trans (Nat.le_mul_of_pos_right _ hc))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < C.ih by omega)
    linarith only [ht,hv]
  obtain ⟨_,_,_,_,_,_,ho,ho',_⟩ := spec C.ho a
  obtain ⟨_,_,_,_,_,_,hi₁,hi',_⟩ := spec C.hi (C.label a)
  have hlo : C.ow ≤ 2*len C.ho a*C.ro := by exact_mod_cast ho
  have hli : C.iw ≤ 2*len C.hi (C.label a)*C.ri := by exact_mod_cast hi₁
  have huo : len C.ho a*C.ro ≤ 2*C.ow := by exact_mod_cast ho'
  have hui : len C.hi (C.label a)*C.ri ≤ 2*C.iw := by exact_mod_cast hi'
  rw [C.original_length,(C.path_spec a).1,reference]
  constructor
  · apply (Nat.mul_le_mul hlo hli).trans
    rw [mul_add,mul_add]
    exact le_add_right (by apply le_of_eq;ring)
  · have h : C.ri*(len C.hi (C.label a)+(C.m+1)) ≤ 11*C.iw := by
      linarith only [hz,hui]
    exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul huo h).trans_eq (by ring))

/-- Lemma 4 with the natural floor convention for any positive connector length
that fits the subdivision budget, including one. No evenness is required. -/
theorem lemma4_general (hv : C.outer.card*(C.m+1) ≤ C.iw*C.ih)
    (hr : 2 ≤ C.ro) (hi : 2 ≤ C.ri) (ho : 2 ≤ C.oh) (hh : 2 ≤ C.ih) :
    (C.ow*C.oh*(C.iw*C.ih) ≤ Fintype.card C.Live ∧
      Fintype.card C.Live ≤ 2*(C.ow*C.oh*(C.iw*C.ih))) ∧
    C.liveDemands.card = C.ro/2*(C.oh/2)*C.outer.card ∧
    ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint
      (fun a => (C.originalPath a).edges.toFinset) ∧
    (∀ a : C.Demand, C.ow*C.iw ≤ 4*(C.ro*C.ri)*(C.originalPath a).length ∧
      C.ro*C.ri*(C.originalPath a).length ≤ 22*(C.ow*C.iw)) ∧
    Fintype.card C.Live*C.inner.card ≤ 648*(edges C.original).card ∧
    (∀ a : C.Demand, (C.originalPath a).IsPath) := by
  have hv' := (Nat.mul_le_mul_left C.outer.card (Nat.le_succ C.m)).trans hv
  exact ⟨⟨C.live_bounds.1,C.live_bounds.2.trans (C.size_bounds hv').2⟩,
    C.live_pairs,C.disjoint_any,C.general_length hv hi hh,C.general_density hv' hr hi ho hh,
    fun a => C.original_simple a (C.simple_any a)⟩
end
end Unlayered.Product.Config
