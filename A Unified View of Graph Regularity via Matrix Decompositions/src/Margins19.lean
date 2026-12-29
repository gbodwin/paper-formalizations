import Energy19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
variable {V J : Type} [Fintype V] [Fintype J]

def mask (f : V → J) (b : J × J) (D : Cut V) : Cut V :=
  (fun i => decide (f i = b.1) && D.1 i, fun j => decide (f j = b.2) && D.2 j)

def cells (f : V → J) (D : J × J → Cut V) := fun b => mask f b (D b)

omit [Fintype V] [Fintype J] in
theorem within_cells (f : V → J) (D : J × J → Cut V) : Within f (cells f D) := by
  intro b p h
  simp [inside,cells,mask] at h
  exact Prod.ext h.1.1 h.2.1

def M (A : Mat V) (f : V → J) (b : J × J) := ∑ p ∈ cell f b, A p
def vol (d : V → ℝ) (f : V → J) (a : J) := side d f (fun _ => true) a

omit [Fintype J] in
theorem formula (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J) (b : J × J)
    (D : Cut V) : rect (coarse A d f) (mask f b D) =
      M A f b * frac d f D.1 b.1 * frac d f D.2 b.2 := by
  calc
    _ = (∑ p ∈ cell f b, if inside D p then d p.1 * d p.2 else 0) * density A d f b := by
      rw [rect,sum_mul,cell,sum_filter]
      apply sum_congr rfl
      intro p _
      rcases b with ⟨u,v⟩
      by_cases hu : f p.1 = u <;> by_cases hv : f p.2 = v <;>
        simp [inside,mask,hu,hv,coarse,full,averaged,block,ite_mul]
    _ = _ := by
      rw [factor,density,weight_factor f hd,frac,frac]
      simp only [M,div_eq_mul_inv,mul_inv]
      ring

theorem row_sum (A : Mat V) (f : V → J) (a : J) (S : V → Bool) :
    ∑ j, rect A (mask f (a,j) (S,fun _ => true)) = side (degree A) f S a := by
  unfold rect
  rw [sum_comm,Fintype.sum_prod_type,side]
  apply sum_congr rfl
  intro i _
  unfold degree
  by_cases hi : f i = a <;> cases h : S i <;> simp [mask,inside,hi,h]

theorem row_total (A : Mat V) (f : V → J) (a : J) :
    ∑ j, M A f (a,j) = vol (degree A) f a := by
  rw [vol,← row_sum]
  apply sum_congr rfl
  intro j _
  simp [M,rect,cell,sum_filter,mask,inside]

omit [Fintype J] in
theorem frac_id {d : V → ℝ} (hd : ∀ i, 0 < d i) (f : V → J) (a : J) (S : V → Bool) :
    vol d f a * frac d f S a = side d f S a := by
  by_cases h : ∃ i, f i = a
  · obtain ⟨i,hi⟩ := h
    have k : 0 < vol d f a := by
      apply sum_pos' _ ⟨i,mem_univ _,by simp [hi,hd]⟩
      intro j _
      split <;> simp [(hd j).le]
    exact mul_div_cancel₀ _ k.ne'
  push Not at h
  simp [vol,side,h]

theorem row_resid (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (f : V → J) (a : J) (S : V → Bool) :
    ∑ j, rect (A - coarse A d f) (mask f (a,j) (S,fun _ => true)) =
      side (degree A) f S a - vol (degree A) f a * frac d f S a := by
  simp_rw [rect_sub]
  rw [sum_sub_distrib,row_sum,← row_total,sum_mul]
  apply congrArg (_ - ·)
  apply sum_congr rfl
  intro j _
  rw [formula A hd]
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,hi⟩ := h
    have k : 0 < vol d f j := by
      apply sum_pos' _ ⟨i,mem_univ _,by simp [hi,hd]⟩
      intro t _
      split <;> simp [(hd t).le]
    have u : frac d f (fun _ => true) j = 1 := div_self k.ne'
    rw [u,mul_one]
  push Not at h
  simp [M,cell,h]

def observed (A : Mat V) (α : ℝ) (i : V) := degree A i + α

omit [Fintype J] in
theorem extra (A : Mat V) (f : V → J) (a : J) (S : V → Bool) (α : ℝ) :
    side (observed A α) f S a = side (degree A) f S a + side (fun _ => α) f S a := by
  simp [side,observed,ite_add_zero,sum_add_distrib]

omit [Fintype J] in
theorem noise (A : Mat V) {α : ℝ} (ha : 0 < α) (he : ∀ i, 0 < observed A α i)
    (f : V → J) (a : J) (S : V → Bool) :
    |vol (degree A) f a * frac (observed A α) f S a - side (degree A) f S a| ≤
      vol (fun _ => α) f a := by
  have e := frac_id he f a S
  rw [vol,extra,extra] at e
  have h : 0 ≤ vol (fun _ => α) f a := by
    apply sum_nonneg
    intro i _
    split <;> simp [ha.le]
  obtain ⟨l,u⟩ := frac_bounds f he S a
  have k := frac_id (fun _ : V => ha) f a S
  obtain ⟨v,w⟩ := frac_bounds f (fun _ : V => ha) S a
  change (vol (degree A) f a + vol (fun _ => α) f a) * _ = _ at e
  exact abs_le.mpr ⟨by linarith only [e,k,mul_le_mul_of_nonneg_left u h,mul_nonneg h v],
    by linarith only [e,k,mul_le_mul_of_nonneg_left w h,mul_nonneg h l]⟩

def drift (f : V → J) (e d : V → ℝ) (a : J) (S : V → Bool) :=
  |frac e f S a - frac d f S a|

theorem drift_total [Nonempty J] (A : Mat V) (hn : ∀ p, 0 ≤ A p)
    {α : ℝ} (ha : 0 < α) (he : ∀ i, 0 < observed A α i) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (f : V → J) (S : J → J → V → Bool) {B : ℝ}
    (bound : ∀ j : J → J, tests (A-coarse A d f)
      (cells f (fun b => (S b.1 (j b.1), fun _ => true))) ≤ B) :
    ∑ a, ∑ b, M A f (a,b) * drift f (observed A α) d a (S a b) ≤
      Fintype.card V * α + B := by
  choose j _hj hj using fun a => univ.exists_max_image
    (fun b => drift f (observed A α) d a (S a b)) univ_nonempty
  have t : ∑ a, vol (fun _ => α) f a = Fintype.card V * α := by
    unfold vol side
    rw [sum_comm]
    simp
  have hb := bound j
  rw [tests,Fintype.sum_prod_type] at hb
  rw [← t]
  apply le_trans _ (add_le_add le_rfl hb)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  let U := S a (j a)
  apply le_trans (b := ∑ b, M A f (a,b) * drift f (observed A α) d a U)
  · exact sum_le_sum fun b h => mul_le_mul_of_nonneg_left (hj a b h)
      (sum_nonneg fun p _ => hn p)
  rw [← sum_mul,row_total,drift]
  have h : 0 ≤ vol (degree A) f a := by
    apply sum_nonneg
    intro i _
    split
    · exact sum_nonneg fun _ _ => hn _
    · exact le_rfl
  have k := (abs_sum_le_sum_abs (fun b =>
    rect (A - coarse A d f) (mask f (a,b) (U, fun _ => true))) univ)
  rw [row_resid A hd] at k
  rw [← abs_of_nonneg h,← abs_mul,mul_sub]
  exact (abs_sub_le _ (side (degree A) f U a) _).trans (add_le_add (noise A ha he f a U) k)

theorem product_error {m a b x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x ∧ x ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (z : ℝ) :
    |z - m * x * y| ≤ |z - m * a * b| + m * |x-a| + m * |y-b| := by
  have k : |m*a*b-m*x*b| ≤ m * |x-a| := by
    rw [show m*a*b-m*x*b = m*(a-x)*b by ring,abs_mul,abs_mul,abs_of_nonneg hm,
      abs_of_nonneg hb.1,abs_sub_comm]
    exact mul_le_of_le_one_right (mul_nonneg hm (abs_nonneg _)) hb.2
  have t : |m*x*b-m*x*y| ≤ m * |y-b| := by
    rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg hx.1,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm hx.2) (abs_nonneg _)
  exact (abs_sub_le _ (m*x*b) _).trans (add_le_add
    ((abs_sub_le _ (m*a*b) _).trans (add_le_add le_rfl k)) t)

end GraphRegularity.Uniform
