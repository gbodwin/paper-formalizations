import GraphRegularity.Compression
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Positive
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

def gate (C : J → Cut V) (w : J → ℝ) (p : V × V) :=
  ∑ j, if inside (C j) p then w j else 0

def meet (C D : Cut V) : Cut V :=
  (fun i => C.1 i && D.1 i,fun i => C.2 i && D.2 i)

omit [Fintype V] in
theorem meet_in (C D : Cut V) (p) :
    inside (meet C D) p = (inside C p && inside D p) := by
  simp [meet,inside,Bool.and_left_comm,Bool.and_assoc]

def SignedExpansion (H : Mat V) (I : Type) [Fintype I] :=
  ∃ (C : I → Cut V) (w : I → ℝ), ∀ p, H p = gate C w p

omit [Fintype V] in
theorem signed_sym (H : Mat V) (h : SignedExpansion H I) :
    SignedExpansion (sym H) (Bool × I) := by
  obtain ⟨C,c,he⟩ := h
  refine ⟨fun i => if i.1 then C i.2 else (C i.2).swap,fun i => c i.2 / 2,fun p => ?_⟩
  rw [sym,he,he]
  unfold gate
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_div,sum_div,sum_div]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    simp [ite_div]
  · apply sum_congr rfl
    intro i _
    simp [inside,ite_div,and_comm]

omit [Fintype V] in
theorem gated_expand (H : Mat V) (h : SignedExpansion H I)
    (C : J → Cut V) (w : J → ℝ) :
    SignedExpansion (fun p => H p - H p * gate C w p) (I ⊕ I × J) := by
  obtain ⟨D,d,he⟩ := h
  refine ⟨Sum.elim D (fun i => meet (D i.1) (C i.2)),
    Sum.elim d (fun i => -(d i.1*w i.2)),fun p => ?_⟩
  change H p - H p * gate C w p = _
  rw [he,gate,gate,gate,Fintype.sum_sum_type,Fintype.sum_prod_type,sub_eq_add_neg,sum_mul,
    ← sum_neg_distrib]
  simp only [Sum.elim_inl,Sum.elim_inr]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  cases h : inside (D i) p <;> cases g : inside (C j) p <;> simp [meet_in,h,g]

theorem gated_test (X : Mat V) (C : J → Cut V) (w : J → ℝ) (D : Cut V) :
    rect (fun p => X p * gate C w p) D = ∑ j, w j * rect X (meet D (C j)) := by
  unfold gate rect
  simp only [mul_sum,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  cases h : inside D p <;> cases g : inside (C j) p <;> simp [meet_in,h,g,mul_comm]

theorem gate_error (G : Graph V) (d : V → ℝ) (hd : ∀ i, 0 < d i)
    (H : Mat V) (C : J → Cut V) (w : J → ℝ)
    (hmask : ∀ p, gate C w p * H p = min 0 (H p))
    (hn : ∀ p, 0 ≤ gate C w p)
    {E : ℝ} (he : ∀ D, |rect (G.adj-full d H) D| ≤ E) (D : Cut V) :
    |rect (G.adj-full d (fun p => H p - H p * gate C w p)) D| ≤
      E + (∑ j, |w j|)*E := by
  let R := G.adj - full d H
  let Z : Mat V := fun p => full d H p * gate C w p
  have hZ : rect Z D ≤ 0 := by
    apply sum_nonpos
    intro p _
    split
    · unfold Z full
      rw [mul_assoc,mul_comm (H p),hmask]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hd _) (hd _)).le (min_le_left _ _)
    · exact le_rfl
  have hR : -rect Z D ≤ rect (fun p => R p * gate C w p) D := by
    rw [rect,← sum_neg_distrib]
    apply sum_le_sum
    intro p _
    split
    · simp only [R,Z,Pi.sub_apply,sub_mul]
      linarith only [mul_nonneg (G.adj_nonneg p) (hn p)]
    · simp
  have hh : |rect Z D| ≤ (∑ j, |w j|)*E := by
    rw [abs_of_nonpos hZ]
    apply hR.trans
    rw [gated_test,sum_mul]
    apply sum_le_sum
    intro j _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _))
  have hid : G.adj - full d (fun p => H p - H p * gate C w p) = R + Z := by
    funext p
    simp only [Pi.sub_apply,Pi.add_apply,R,Z,full]
    ring
  rw [hid,show rect (R+Z) D = rect R D + rect Z D by
    rw [rect,rect,rect,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split <;> simp]
  exact (abs_add_le _ _).trans (add_le_add (he D) hh)

theorem rectify (G : Graph V) (d : V → ℝ) (hd : ∀ i, 0 < d i)
    (H : Mat V) (hs : SignedExpansion H I) (C : J → Cut V) (w : J → ℝ)
    (hmask : ∀ p, gate C w p * H p = min 0 (H p))
    (hn : ∀ p, 0 ≤ gate C w p)
    {E : ℝ} (he : ∀ D, |rect (G.adj-full d H) D| ≤ E) :
    ∃ Y : Graph V, Y.node = d ∧ SignedExpansion Y.edge (Bool × (I ⊕ I × J)) ∧
      ∀ D, |rect (G.adj - Y.adj) D| ≤ E + (∑ j, |w j|)*E := by
  let Z : Mat V := fun p => H p - H p * gate C w p
  have hZ (p) : 0 ≤ Z p := by
    unfold Z
    rw [mul_comm (H p),hmask]
    exact sub_nonneg.mpr (min_le_right _ _)
  let Y : Graph V := ⟨d,sym Z,hd,
    fun p => div_nonneg (add_nonneg (hZ p) (hZ p.swap)) (by norm_num),
    fun p => by simp [sym,add_comm]⟩
  exact ⟨Y,rfl,signed_sym _ (gated_expand H hs C w),
    sym_error G d Z (gate_error G d hd H C w hmask hn he)⟩

theorem rectified10 (G : Graph V) {d : V → ℝ} {r : ℕ} {B : ℝ}
    (hr : 0 < r) (h : Pseudo G.adj d r B) :
    ∃ i < r, ∀ (J : Type) [Fintype J] (C : J → Cut V) (w : J → ℝ),
      (∀ p, gate C w p * output G.adj d i p = min 0 (output G.adj d i p)) →
      (∀ p, 0 ≤ gate C w p) →
      ∃ Y : Graph V, Y.node = d ∧
        SignedExpansion Y.edge (Bool × (Fin i ⊕ Fin i × J)) ∧
        ∀ D, |rect (G.adj - Y.adj) D| * Real.sqrt r ≤ (1 + ∑ j, |w j|)*B := by
  obtain ⟨i,hi,he⟩ := lemma10 G.adj hr h
  have hs : SignedExpansion (output G.adj d i) (Fin i) := cuts _ h.1 i
  have hp : 0 < Real.sqrt (r:ℝ) := by positivity
  refine ⟨i,hi,?_⟩
  intro J inst C w hc hw
  obtain ⟨Y,hy,hx,hb⟩ := rectify G d h.1 _ hs C w hc hw
    (fun D => (le_div_iff₀ hp).mpr (he D))
  refine ⟨Y,hy,hx,fun D => ?_⟩
  apply (mul_le_mul_of_nonneg_right (hb D) hp.le).trans
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',add_mul,one_mul]

end GraphRegularity.Positive
