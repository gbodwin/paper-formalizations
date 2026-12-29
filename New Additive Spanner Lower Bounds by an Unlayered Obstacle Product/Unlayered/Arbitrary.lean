import Unlayered.Original
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config) (a : C.Demand)

theorem ray_injective {w h r : ℕ} {W : Finset Vec} (hg : Conditions w h r W)
    (b : Index w h r W) {i j : ℕ} (hi : i ≤ len hg b) (hj : j ≤ len hg b)
    (he : point hg b i = point hg b j) : i = j := by
  have hx := (coords hg b hi).1
  rw [he,(coords hg b hj).1] at hx
  have hv := (hg.shape _ b.2.property).1
  have ht := b.1.property.1
  unfold x at ht
  have hp : 0 < b.2.val.1 := by omega
  exact_mod_cast (mul_right_cancel₀ hp.ne' (add_left_cancel hx)).symm

abbrev Visits := Fin (len C.ho a) × (Fin (len C.hi (C.label a)+1) ⊕ Fin C.m)

def visit : C.Visits a → C.Node
  | (i,.inl j) => C.localPoint a i j
  | (i,.inr j) => .inr ((C.loc a i,a.2),j)

theorem visit_inj : Function.Injective (C.visit a) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  cases j <;> cases l <;> simp only [visit,localPoint,inside,Sum.inl.injEq,
    Sum.inr.injEq,Prod.mk.injEq] at he
  · exact Prod.ext (Fin.ext (ray_injective C.ho a i.isLt.le k.isLt.le he.1))
      (congrArg Sum.inl (Fin.ext (ray_injective C.hi (C.label a)
        (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_of_lt_succ (Fin.isLt _)) he.2)))
  · cases he
  · cases he
  · exact Prod.ext (Fin.ext (ray_injective C.ho a i.isLt.le k.isLt.le he.1.1))
      (congrArg Sum.inr he.2)

theorem visit_mem (v : C.Visits a) : C.visit a v ∈ (C.path a).support := by
  have lift {e : Sym2 C.Node} (he : e ∈ C.route a) : e ∈ (C.path a).edges := by
    rw [← (C.path_spec a).2,List.mem_toFinset] at he
    exact he
  rcases v with ⟨i,j|j⟩
  · by_cases hj : j.val < len C.hi (C.label a)
    · exact (C.path a).fst_mem_support_of_mem_edges (u := C.localPoint a i (j.val+1))
        (lift (mem_biUnion.mpr ⟨i,mem_range.mpr i.isLt,mem_union.mpr
          (.inl (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))⟩))
    · have h : C.visit a (i,.inl j) = C.slot a i 0 := by
        change C.localPoint a i j = C.stop a i
        unfold localPoint
        rw [show j.val = len C.hi (C.label a) by omega,last_point]
        rfl
      rw [h]
      exact (C.path a).fst_mem_support_of_mem_edges (u := C.slot a i 1)
        (lift (mem_biUnion.mpr ⟨i,mem_range.mpr i.isLt,mem_union.mpr
          (.inr (mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩))⟩))
  · have h : C.visit a (i,.inr j) = C.slot a i (j.val+1) := by
      rw [slot,dite_eq_left j.isLt]; rfl
    rw [h]
    exact (C.path a).snd_mem_support_of_mem_edges (t := C.slot a i j)
      (lift (mem_biUnion.mpr ⟨i,mem_range.mpr i.isLt,mem_union.mpr
        (.inr (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt j.isLt),rfl⟩))⟩))

theorem simple_any : (C.path a).IsPath := by
  let S := univ.image (C.visit a)
  have hn : (C.pair a).2 ∉ S := by
    intro h
    obtain ⟨⟨i,j|j⟩,_,he⟩ := mem_image.mp h
    · exact (Nat.ne_of_lt i.isLt) (ray_injective C.ho a i.isLt.le le_rfl
        (Prod.mk.inj (Sum.inl.inj he)).1)
    · cases he
  have hsub : insert (C.pair a).2 S ⊆ (C.path a).support.toFinset := by
    intro x hx
    rw [List.mem_toFinset]
    rcases mem_insert.mp hx with rfl|hx
    · exact (C.path a).end_mem_support
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact C.visit_mem a v
  have hh := card_le_card hsub
  rw [card_insert_of_notMem hn,show S = _ from rfl,card_image_of_injective _ (C.visit_inj a),
    card_univ,List.card_toFinset] at hh
  have hl : (C.path a).support.length ≤ (C.path a).support.dedup.length := by
    rw [Walk.length_support,(C.path_spec a).1,reference]
    simpa only [Visits,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
      add_assoc,add_comm 1 C.m] using hh
  have he := (List.dedup_sublist (C.path a).support).eq_of_length_le hl
  rw [Walk.isPath_def,← he]
  exact List.nodup_dedup _

theorem lemma4_any (hm : 0 < C.m) (hv : C.outer.card*C.m ≤ C.iw*C.ih)
    (hr : 0 < C.ro) (hi : 0 < C.ri)
    (er : 2 ∣ C.ro) (eh : 2 ∣ C.oh) (ei : 2 ∣ C.ri) (ej : 2 ∣ C.ih)
    (hz : ∀ a : C.Demand, C.m+1 ≤ len C.hi (C.label a)) :
    C.OriginalProperties where
  size := ⟨C.live_bounds.1,C.live_bounds.2.trans (C.size_bounds hv).2⟩
  count := C.live_pairs
  disjoint := C.original_disjoint hm
  lengths a := by rw [original_length]; exact C.length_bounds a (hz a)
  dense := by
    rw [C.original_count]
    have he : (edges C.product).card ≤ (edges C.full).card :=
      card_le_card (edgeFinset_mono C.sub_full)
    exact (Nat.mul_le_mul_right _ C.live_bounds.2).trans
      ((C.density hv hr hi er eh ei ej).trans (Nat.mul_le_mul_left 128 (C.mass_le.trans he)))
  paths a := C.original_simple a (C.simple_any a)
end
end Unlayered.Product.Config
