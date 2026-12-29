import GraphRegularity.Positive
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Positive
variable {V L : Type} [Fintype V] [Fintype L]

def unit (m : ℕ) : ℝ := (2^m : ℝ)⁻¹
def rem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => rem x i - if unit (i+1) ≤ rem x i then unit (i+1) else 0

def bit (x : ℝ) (i : ℕ) := decide (unit (i+1) ≤ rem x i)
def trunc (m : ℕ) (x : ℝ) := ∑ i : Fin m, if bit x i.val then unit (i.val+1) else 0

theorem unit_pos (i) : 0 < unit i := by unfold unit; positivity
theorem trunc_nn (m : ℕ) (x : ℝ) : 0 ≤ trunc m x := by
  apply sum_nonneg
  intro i _
  split
  · exact (unit_pos _).le
  · exact le_rfl

theorem precise (m : ℕ) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ x - trunc m x ∧ x - trunc m x ≤ unit m := by
  have he : trunc m x = x - rem x m := by
    unfold trunc
    rw [Fin.sum_univ_eq_sum_range (fun i => if bit x i then unit (i+1) else 0)]
    induction m with
    | zero => simp [rem]
    | succ m ih =>
      rw [sum_range_succ,ih,rem]
      simp only [bit,decide_eq_true_eq]
      ring
  rw [he,sub_sub_cancel]
  clear he
  induction m with
  | zero => simpa [rem,unit] using hx
  | succ i ih =>
    have hu : unit i = 2 * unit (i+1) := by
      unfold unit
      rw [pow_succ]
      field_simp
    rw [rem]
    split
    next h =>
      refine ⟨sub_nonneg.mpr h,sub_le_iff_le_add.mpr (ih.2.trans_eq ?_)⟩
      rw [hu,two_mul]
    next h => rw [sub_zero]; exact ⟨ih.1,(lt_of_not_ge h).le⟩

def fraction (A : Mat V) (q : V → ℝ) (f : V → L) (a : L) (j : V) :=
  (∑ i ∈ fiber f a, A (i,j)) / q j

omit [Fintype L] in
theorem fraction_bound (G : Graph V) (q : V → ℝ) (hq : ∀ i, 0 < q i)
    (hdom : ∀ i, degree G.adj i ≤ q i) (f : V → L) (a : L) (j : V) :
    0 ≤ fraction G.adj q f a j ∧ fraction G.adj q f a j ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => G.adj_nonneg _) (hq j).le,?_⟩
  apply (div_le_one (hq j)).mpr
  apply le_trans _ (hdom j)
  apply (sum_le_univ_sum_of_nonneg (fun i => G.adj_nonneg (i,j))).trans
  exact le_of_eq (sum_congr rfl fun i _ => G.adj_symm (j,i))

def direct (A : Mat V) (q : V → ℝ) (f : V → L) (m : ℕ) : Mat V :=
  fun p => trunc m (fraction A q f (f p.1) p.2) / volume q f (f p.1)

def cut (A : Mat V) (q : V → ℝ) (f : V → L) {m : ℕ} (u : L × Fin m) : Cut V :=
  (fun i => decide (f i = u.1),fun j => bit (fraction A q f u.1 j) u.2.val)

def coeff (q : V → ℝ) (f : V → L) {m : ℕ} (u : L × Fin m) :=
  unit (u.2.val+1) / volume q f u.1

theorem digits (A : Mat V) (q : V → ℝ) (f : V → L) (m : ℕ) (p : V × V) :
    direct A q f m p =
      ∑ u : L × Fin m, if inside (cut A q f u) p then coeff q f u else 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single (f p.1)]
  · rw [direct,trunc,sum_div]
    apply sum_congr rfl
    intro i _
    simp [inside,cut,coeff,ite_div]
  · intro a ha
    apply sum_eq_zero
    intro i _
    simp [inside,cut,Ne.symm ha]

omit [Fintype L] in
theorem point (G : Graph V) (q : V → ℝ) (hq : ∀ i, 0 < q i)
    (hdom : ∀ i, degree G.adj i ≤ q i) (f : V → L) (m : ℕ) (i j : V) :
    |(compressed G.adj q f - full q (direct G.adj q f m)) (i,j)| ≤
      q i / volume q f (f i) * (q j * unit m) := by
  let x := fraction G.adj q f (f i) j
  have hp := weight_pos q hq f i
  have hj := hq j
  have he : (compressed G.adj q f - full q (direct G.adj q f m)) (i,j) =
      q i / volume q f (f i) * (q j * (x - trunc m x)) := by
    simp only [Pi.sub_apply,compressed,full,direct]
    change q i * _ / _ - q i * q j * (trunc m x / _) = _
    have hx : q j * x = ∑ t ∈ fiber f (f i), G.adj (t,j) := mul_div_cancel₀ _ hj.ne'
    rw [← hx]
    ring
  have hx := precise m (fraction_bound G q hq hdom f (f i) j)
  rw [he,abs_of_nonneg (mul_nonneg (div_nonneg (hq i).le hp.le) (mul_nonneg hj.le hx.1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 hj.le)
    (div_nonneg (hq i).le hp.le)

theorem sum_ratio (q : V → ℝ) (f : V → L) :
    ∑ i, q i / volume q f (f i) ≤ Fintype.card L := by
  rw [← sum_fiberwise univ f]
  calc
    _ ≤ ∑ _ : L, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      change ∑ i ∈ fiber f a, _ ≤ _
      calc
        _ = ∑ i ∈ fiber f a, q i / volume q f a := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ ≤ 1 := by
          rw [← sum_div]
          change volume q f a / volume q f a ≤ 1
          by_cases h : volume q f a = 0
          · simp [h]
          · exact (div_self h).le
    _ = _ := by simp

theorem digit_error (G : Graph V) (q : V → ℝ) (hq : ∀ i, 0 < q i)
    (hdom : ∀ i, degree G.adj i ≤ q i) (f : V → L) (m : ℕ) (C : Cut V) :
    |rect (compressed G.adj q f - full q (direct G.adj q f m)) C| ≤
      Fintype.card L * (mass q * unit m) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, q i / volume q f (f i) * (q j * unit m) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply le_trans _ (point G q hq hdom f m i j)
      split <;> simp
    _ = (∑ i, q i / volume q f (f i)) * (mass q * unit m) := by
      simp only [mass,← mul_sum,← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_ratio q f)
      (mul_nonneg (mass_nn hq) (unit_pos m).le)

end GraphRegularity.Positive
