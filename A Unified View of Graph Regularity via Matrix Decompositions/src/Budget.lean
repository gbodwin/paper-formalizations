import Padding
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Padding
variable {V L : Type} [Fintype V] [Fintype L]

def part (f : V → L) (i : L) : Finset V := univ.filter fun v => f v = i

omit [Fintype L] in
theorem cell_eq (f : V → L) (z : L × L) :
    cell f z = part f z.1 ×ˢ part f z.2 := by
  rcases z with ⟨i,j⟩
  ext x
  simp [cell,part]

omit [Fintype L] in
theorem vol_eq (f : V → L) {d : V → ℝ} (hd : ∀ v, 0 < d v) (z : L × L) :
    weight d f z = vol d (part f z.1) * vol d (part f z.2) := by
  rw [weight_factor f hd]
  simp [vol,part,sum_filter,side]

theorem row_sum (A : Mat V) (f : V → L) (S : Finset V) :
    ∑ j, e A S (part f j) = e A S univ := by
  simp only [e,sum_product,part]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_fiberwise univ f (fun j => A (i,j))

theorem block_sum (A : Mat V) (f : V → L) :
    ∑ z : L × L, e A (part f z.1) (part f z.2) = total A := by
  simp_rw [e,← cell_eq]
  exact sum_fiberwise univ (fun v : V × V => (f v.1,f v.2)) A

variable {A : Mat V} {μ d : V → ℝ} {η C : ℝ} (h : Data A μ η C)
include h

omit h in
theorem ratios (f : V → L) (hs : Function.Surjective f)
    (hd : ∀ v, 0 < d v) (hh : ∀ S T, e A S T ≤ vol d S) :
    ∑ z : L × L, e A (part f z.1) (part f z.2) / vol d (part f z.1) ≤ Fintype.card L := by
  rw [Fintype.sum_prod_type]
  apply le_trans (b := ∑ _ : L, (1:ℝ))
  · apply sum_le_sum
    intro i _
    obtain ⟨v,hv⟩ := hs i
    have hp : 0 < vol d (part f i) := sum_pos (fun v _ => hd v)
      ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    dsimp only
    rw [← sum_div,row_sum]
    exact (div_le_one hp).mpr (hh _ _)
  · simp

omit h in
theorem point {x y a W k : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (hb : a ≤ C * x * y + k * (x + y)) :
    x*y * (W*a/(x*y))^2 ≤ W^2 * (C*a + k*(a/x+a/y)) := by
  have hz : a * a ≤ (C*x*y+k*(x+y))*a := mul_le_mul_of_nonneg_right hb ha
  apply le_trans (b := W^2 * (a*a / (x*y)))
  · exact le_of_eq (by field_simp)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg W)
  apply (div_le_iff₀ (mul_pos hx hy)).mpr
  exact hz.trans_eq (by field_simp; ring)

theorem energy_bound (R : Mat V) {W : ℝ} (hr : ∀ z, R z = W * A z)
    (f : V → L) (hs : Function.Surjective f) (hc : (Fintype.card L:ℝ)*η ≤ 1)
    (hd : ∀ v, 0 < d v) (hh : ∀ S T, e A S T ≤ vol d S)
    (hu : ∀ S T, e A S T ≤ C * vol d S * vol d T + (4*C+1)*η*(vol d S + vol d T)) :
    ∑ z, weight d f z * density R d f z ^ 2 ≤ W^2 * (10*C+2) := by
  let a := fun z : L × L => e A (part f z.1) (part f z.2)
  let x := fun i => vol d (part f i)
  have hx (i) : 0 < x i := by
    obtain ⟨v,hv⟩ := hs i
    exact sum_pos (fun v _ => hd v) ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have h1 : (∑ z, a z / x z.1) ≤ Fintype.card L := ratios f hs hd hh
  have h2 : (∑ z, a z / x z.2) ≤ Fintype.card L := by
    apply le_trans _ h1
    apply le_of_eq
    apply Fintype.sum_equiv (Equiv.prodComm L L)
    rintro ⟨i,j⟩
    exact congrArg (· / x j) (esymm h (part f i) (part f j))
  let k := (4*C+1)*η
  apply le_trans (b := ∑ z, W^2 * (C*a z + k*(a z/x z.1 + a z/x z.2)))
  · apply sum_le_sum
    intro z _
    have hsum : ∑ v ∈ cell f z, R v = W * a z := by
      simp_rw [hr,← mul_sum,cell_eq]
      rfl
    rw [density,hsum,vol_eq f hd]
    exact point (hx _) (hx _) (enn h _ _) (hu _ _)
  rw [← mul_sum, sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg W)
  have hC := h.const
  have hη := h.eta
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ k by unfold k; positivity)
  have h4 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*C+1 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h.budget hC
  rw [show ∑ z, a z = total A from block_sum A f]
  unfold k at *
  linarith only [h3,h4,h5]

def factor (C : ℝ) := (3 + 3*C) * Real.sqrt (10*C+2)

theorem uniform (R : Mat V) {W : ℝ} (hw : 0 < W) (hr : ∀ z, R z = W * A z) :
    ∃ d : V → ℝ, (∀ v, 0 < d v) ∧ mass d ≤ 3+3*C ∧
    ∀ r : ℕ, (4:ℝ)^r * η ≤ 1 → Pseudo R d r (factor C * W) := by
  obtain ⟨d,hd,hm,hh,hu⟩ := witness h
  refine ⟨d,hd,hm,fun r hn => ⟨hd,?_⟩⟩
  obtain ⟨B,c,hc⟩ := cuts R hd r
  obtain ⟨f,hf⟩ := refinement B c hc
  let g := Set.rangeFactorization f
  have hcard : (Fintype.card (Set.range f) : ℝ)*η ≤ 1 := by
    have hle := Fintype.card_le_of_injective (Subtype.val : Set.range f → Label r)
      Subtype.val_injective
    rw [label_card] at hle
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hle : (Fintype.card (Set.range f) : ℝ) ≤ 4^r) h.eta.le).trans hn
  have hb := projection_bound R r hd g
    (fun x y hx hy => hf x y (congrArg Subtype.val hx) (congrArg Subtype.val hy))
  have he := hb.trans (energy_bound h R hr g Set.rangeFactorization_surjective hcard hd hh hu)
  have hC := h.const
  have hl : ‖approx (input R d) (atom d) r‖ ≤ W * Real.sqrt (10*C+2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact he
  exact (mul_le_mul hm hl (norm_nonneg _) (by positivity)).trans_eq (by unfold factor; ring)

end GraphRegularity.Padding
