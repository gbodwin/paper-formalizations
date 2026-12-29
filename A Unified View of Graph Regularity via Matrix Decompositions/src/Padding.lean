import GraphRegularity.Core

noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Padding
variable {V : Type} [Fintype V]

def vol (μ : V → ℝ) (S : Finset V) := ∑ v ∈ S, μ v
def e (A : Mat V) (S T : Finset V) := ∑ p ∈ S ×ˢ T, A p

structure Data (A : Mat V) (μ : V → ℝ) (η C : ℝ) : Prop where
  pos : ∀ v, 0 < μ v
  unit : mass μ = 1
  nn : ∀ z, 0 ≤ A z
  sym : ∀ z, A z.swap = A z
  budget : total A ≤ 2
  eta : 0 < η
  const : 0 ≤ C
  pad : ∃ P, η ≤ vol μ P ∧ vol μ P ≤ 2 * η
  large : ∀ S T, η ≤ vol μ S → η ≤ vol μ T → e A S T ≤ C * vol μ S * vol μ T

variable {A : Mat V} {μ : V → ℝ} {η C : ℝ} (h : Data A μ η C)
include h

theorem vnn (S : Finset V) : 0 ≤ vol μ S := sum_nonneg fun v _ => (h.pos v).le

theorem vmono {S T : Finset V} (hst : S ⊆ T) : vol μ S ≤ vol μ T :=
  sum_le_sum_of_subset_of_nonneg hst (fun v _ _ => (h.pos v).le)

theorem vunion (S T : Finset V) : vol μ (S ∪ T) ≤ vol μ S + vol μ T := by
  have he : vol μ (S ∪ T) + vol μ (S ∩ T) = vol μ S + vol μ T :=
    sum_union_inter
  exact (le_add_of_nonneg_right (vnn h (S ∩ T))).trans_eq he

theorem enn (S T : Finset V) : 0 ≤ e A S T := sum_nonneg fun v _ => h.nn v

theorem emono {S T U W : Finset V} (hs : S ⊆ U) (ht : T ⊆ W) :
    e A S T ≤ e A U W :=
  sum_le_sum_of_subset_of_nonneg (product_subset_product hs ht) (fun v _ _ => h.nn v)

theorem esymm (S T : Finset V) : e A S T = e A T S := by
  rw [e,e,sum_product,sum_product,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact h.sym (i,j)

theorem padded {S T : Finset V} (hs : vol μ S ≤ η) (ht : η ≤ vol μ T) :
    e A S T ≤ C * (3 * η) * vol μ T := by
  obtain ⟨P,hp,hp'⟩ := h.pad
  have hv : vol μ (S ∪ P) ≤ 3 * η := by linarith only [vunion h S P,hs,hp']
  exact (emono h (subset_union_left (s₂ := P)) (Subset.refl T)).trans
    ((h.large _ _ (hp.trans (vmono h subset_union_right)) ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv h.const) (vnn h T)))

-- Maximize the internal excess on sets of volume at most 4η.
theorem exceptional :
    ∃ U : Finset V, vol μ U ≤ η ∧ e A U univ ≤ 3*C*η ∧
      ∀ S T, vol μ S ≤ η → vol μ T ≤ η →
        e A S T ≤ 4*C*η * (vol μ S + vol μ T) + e A (S ∩ U) univ := by
  let F := univ.filter (fun U : Finset V => vol μ U ≤ 4*η)
  let val := fun U => e A U U - 4*C*η * vol μ U
  have he := h.eta
  have hc := h.const
  have h0 : (∅ : Finset V) ∈ F := mem_filter.mpr ⟨mem_univ _, by rw [vol,sum_empty]; positivity⟩
  obtain ⟨Z,hz,hbest⟩ := F.exists_max_image val ⟨_,h0⟩
  have pick : ∃ U, vol μ U ≤ η ∧ ∀ X ∈ F, val X ≤ val U := by
    rcases le_total (vol μ Z) η with ha|ha
    · exact ⟨Z,ha,hbest⟩
    have hz' := (mem_filter.mp hz).2
    have bound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz' hc) (vnn h Z)
    refine ⟨∅,by simpa [vol] using he.le,fun X hx => (hbest X hx).trans ?_⟩
    simp only [val,e,empty_product,sum_empty,vol,mul_zero,sub_zero]
    change e A Z Z - 4*C*η * vol μ Z ≤ 0
    linarith only [h.large Z Z ha ha,bound]
  obtain ⟨U,hu,hu'⟩ := pick
  have ht : vol μ univ = 1 := h.unit
  have hh : η ≤ vol μ univ := by
    obtain ⟨P,hp,_⟩ := h.pad
    exact hp.trans (vmono h (subset_univ P))
  refine ⟨U,hu,?_,?_⟩
  · have hp := padded h hu hh
    rw [ht] at hp
    linarith only [hp]
  intro S T hs ht'
  let X := U ∪ (S ∪ T)
  have hx : vol μ X ≤ vol μ U + (vol μ S + vol μ T) :=
    (vunion h U _).trans (add_le_add_right (vunion h S T) _)
  have hx' : X ∈ F := mem_filter.mpr ⟨mem_univ _,by linarith only [hu,hs,ht',he,hx]⟩
  have ha := hu' X hx'
  unfold val at ha
  have hb : e A U U + e A (S \ U) T ≤ e A X X := by
    have hd : Disjoint (U ×ˢ U) ((S \ U) ×ˢ T) := by
      refine disjoint_left.mpr fun p hp hq => ?_
      exact (mem_sdiff.mp (mem_product.mp hq).1).2 (mem_product.mp hp).1
    unfold e
    rw [← sum_union hd]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => h.nn p)
    apply union_subset (product_subset_product subset_union_left subset_union_left)
    exact product_subset_product (sdiff_subset.trans
      (subset_union_left.trans subset_union_right)) (subset_union_right.trans subset_union_right)
  have hspl : e A S T = e A (S \ U) T + e A (S ∩ U) T := by
    simp only [e,sum_product]
    rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  linarith only [ha,hb,hspl,emono h (Subset.refl (S ∩ U)) (subset_univ T),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*C*η by positivity)]

omit h in
def diag (A : Mat V) (μ : V → ℝ) (η : ℝ) (U : Finset V) (v : V) :=
  μ v + degree A v + (if v ∈ U then degree A v else 0) / η

omit h in
theorem diag_vol (A : Mat V) (μ : V → ℝ) (η : ℝ) (U S : Finset V) :
    vol (diag A μ η U) S = vol μ S + e A S univ + e A (S ∩ U) univ / η := by
  simp only [vol,diag,sum_add_distrib,← sum_div,← sum_filter,e,sum_product,degree]
  congr 3

theorem witness :
    ∃ d : V → ℝ, (∀ v, 0 < d v) ∧ mass d ≤ 3 + 3*C ∧
      (∀ S T, e A S T ≤ vol d S) ∧
      ∀ S T, e A S T ≤ C * vol d S * vol d T + (4*C+1)*η*(vol d S + vol d T) := by
  obtain ⟨U,hu,hb,ha⟩ := exceptional h
  let d := diag A μ η U
  have he := h.eta
  have hc := h.const
  have hn (i) : 0 ≤ degree A i := sum_nonneg fun j _ => h.nn _
  have hd (i) : 0 < d i := by
    unfold d diag
    apply add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (h.pos _) (hn _))
    exact div_nonneg (by split; exact hn _; exact le_rfl) he.le
  have hv (S) : vol μ S ≤ vol d S := by
    rw [show vol d S = _ from diag_vol A μ η U S]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (enn h _ _))
      (div_nonneg (enn h _ _) he.le)
  have hz (S) := (vnn h S).trans (hv S)
  refine ⟨d,hd,?_,?_,?_⟩
  · change vol d univ ≤ _
    rw [diag_vol,univ_inter,show vol μ univ = 1 from h.unit,
      show e A univ univ = total A by simp [e,total]]
    linarith only [h.budget,(div_le_iff₀ he).mpr hb]
  · intro S T
    have h1 := emono h (Subset.refl S) (subset_univ T)
    unfold d
    rw [diag_vol]
    linarith only [h1,vnn h S,div_nonneg (enn h (S ∩ U) univ) he.le]
  intro S T
  have nonneg : 0 ≤ C * vol d S * vol d T :=
    mul_nonneg (mul_nonneg hc (hz S)) (hz T)
  have add (B) : C * (3*η) * vol μ B ≤ (4*C+1)*η * vol d B := by
    apply mul_le_mul _ (hv B) (vnn h B) (by positivity)
    nlinarith [mul_nonneg hc he.le]
  have left := mul_nonneg (show 0 ≤ (4*C+1)*η by positivity) (hz S)
  have right := mul_nonneg (show 0 ≤ (4*C+1)*η by positivity) (hz T)
  rcases le_total η (vol μ S) with hs|hs <;> rcases le_total η (vol μ T) with ht|ht
  · have lg := mul_le_mul (mul_le_mul_of_nonneg_left (hv S) hc) (hv T)
      (vnn h T) (mul_nonneg hc (hz S))
    linarith only [h.large _ _ hs ht,lg,left,right]
  · rw [esymm h S T]
    linarith only [padded h ht hs,add S,right,nonneg]
  · linarith only [padded h hs ht,add T,left,nonneg]
  · have hf : e A (S ∩ U) univ ≤ vol d S * η := by
      apply (div_le_iff₀ he).mp
      unfold d
      rw [diag_vol]
      exact le_add_of_nonneg_left (add_nonneg (vnn h S) (enn h S univ))
    have hu' := mul_le_mul_of_nonneg_left (add_le_add (hv S) (hv T))
      (show 0 ≤ 4*C*η by positivity)
    linarith only [nonneg,ha S T hs ht,hf,hu',mul_nonneg he.le (hz T)]

end GraphRegularity.Padding
