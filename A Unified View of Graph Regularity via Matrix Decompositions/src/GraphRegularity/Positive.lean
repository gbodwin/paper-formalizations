import GraphRegularity.Short
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Positive
variable {V L : Type} [Fintype V] [Fintype L]

def row (A : Mat V) (T : V → Bool) (i : V) :=
  ∑ j, if T j then A (i,j) else 0

def allV (V : Type) := fun _ : V => true

theorem row_all (A : Mat V) (i) : row A (allV V) i = degree A i := by
  simp [row,allV,degree]

theorem by_row (A : Mat V) (C : Cut V) :
    rect A C = ∑ i, if C.1 i then row A C.2 i else 0 := by
  rw [rect,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  cases h : C.1 i <;> simp [row,h,inside]

theorem row_l1 (A : Mat V) (T : V → Bool) {E : ℝ} (h : ∀ C, |rect A C| ≤ E) :
    ∑ i, |row A T i| ≤ 2 * E := by
  let P := fun i => decide (0 ≤ row A T i)
  let N := fun i => decide (¬0 ≤ row A T i)
  have he : ∑ i, |row A T i| = rect A (P,T) - rect A (N,T) := by
    rw [by_row,by_row,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ row A T i
    · simp [P,N,hi,not_lt.mpr hi,abs_of_nonneg hi]
    · simp [P,N,hi,abs_of_neg (not_le.mp hi)]
  rw [he]
  linarith only [(abs_le.mp (h (P,T))).2,(abs_le.mp (h (N,T))).1]

theorem row_sub (A B : Mat V) (T : V → Bool) (i) :
    row (A - B) T i = row A T i - row B T i := by
  rw [row,row,row,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  cases h : T j <;> simp

theorem rect_l1 (A : Mat V) (C : Cut V) :
    |rect A C| ≤ ∑ i, |row A C.2 i| := by
  rw [by_row]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  split <;> simp

def fiber (f : V → L) (a : L) := univ.filter fun i => f i = a
def volume (q : V → ℝ) (f : V → L) (a : L) :=
  ∑ i ∈ fiber f a, q i

def compressed (A : Mat V) (q : V → ℝ) (f : V → L) : Mat V :=
  fun p => q p.1 * (∑ i ∈ fiber f (f p.1), A (i,p.2)) / volume q f (f p.1)

omit [Fintype L] in
theorem weight_pos (q : V → ℝ) (hq : ∀ i, 0 < q i) (f : V → L) (i : V) :
    0 < volume q f (f i) :=
  sum_pos (fun j _ => hq j) ⟨i,by simp [fiber]⟩

omit [Fintype L] in
theorem rows_compressed (A : Mat V) (q : V → ℝ) (f : V → L) (T : V → Bool) (v : V) :
    row (compressed A q f) T v =
    q v * ((∑ i ∈ fiber f (f v), row A T i) / volume q f (f v)) := by
  simp only [row,compressed]
  rw [sum_comm (s := fiber f (f v)),← mul_div_assoc,mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  cases h : T j <;> simp

omit [Fintype L] in
theorem alpha_bound (A : Mat V) (hn : ∀ p, 0 ≤ A p)
    (q : V → ℝ) (hq : ∀ i, 0 < q i) (hdom : ∀ i, degree A i ≤ q i)
    (f : V → L) (T : V → Bool) (v : V) :
    let u := (∑ i ∈ fiber f (f v), row A T i) / volume q f (f v)
    0 ≤ u ∧ u ≤ 1 := by
  have hp := weight_pos q hq f v
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => by split; exact hn _; exact le_rfl) hp.le
  · apply (div_le_one hp).mpr
    apply sum_le_sum
    intro i _
    apply le_trans _ (hdom i)
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact hn _

-- A weighted multiple of a fixed sign has equal absolute sum and sum of absolutes.
omit [Fintype V] in
theorem one_sign (F : Finset V) (d : V → ℝ) (hd : ∀ i, 0 < d i)
    (g e : V → ℝ) (a : ℝ) (he : ∀ i ∈ F, g i = e i + d i * a) (hz : ∑ i ∈ F, g i = 0) :
    ∑ i ∈ F, |g i| ≤ 2 * ∑ i ∈ F, |e i| := by
  have h1 := sum_congr (s₁ := F) (s₂ := F) rfl he
  rw [hz,sum_add_distrib,← sum_mul] at h1
  have h2 : (∑ i ∈ F, d i) * |a| ≤ ∑ i ∈ F, |e i| := by
    rw [← abs_of_nonneg (sum_nonneg fun i (_ : i ∈ F) => (hd i).le),← abs_mul,
      show (∑ i ∈ F,d i)*a = -∑ i ∈ F,e i by linarith,abs_neg]
    exact abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ i ∈ F, (|e i| + d i*|a|) := by
      apply sum_le_sum
      intro i hi
      rw [he i hi,← abs_of_pos (hd i),← abs_mul,abs_of_pos (hd i)]
      exact abs_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib,← sum_mul]; linarith

omit [Fintype L] in
theorem local_error (A : Mat V) (hn : ∀ p, 0 ≤ A p)
    (d : V → ℝ) (hd : ∀ i, 0 < d i) (q : V → ℝ) (hq : ∀ i, 0 < q i)
    (c : ℝ) (hc : 0 ≤ c) (hdef : ∀ i, q i = degree A i + c*d i)
    (f : V → L) (H : Mat V) (hf : ∀ i j, f i = f j → ∀ k, H (i,k) = H (j,k))
    (T : V → Bool) (a : L) :
    let E := A - full d H
    (∑ i ∈ fiber f a, |row (A-compressed A q f) T i|) ≤
      2 * ∑ i ∈ fiber f a, (|row E T i| + |row E (allV V) i|) := by
  intro E
  rcases (fiber f a).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨v,hv⟩ := he
  obtain rfl := (mem_filter.mp hv).2.symm
  let F := fiber f (f v)
  let u := (∑ i ∈ F,row A T i) / volume q f (f v)
  have hu : 0 ≤ u ∧ u ≤ 1 := alpha_bound A hn q hq
    (fun i => by rw [hdef]; exact le_add_of_nonneg_right (mul_nonneg hc (hd i).le)) f T v
  let g := row (A-compressed A q f) T
  let e (i : V) := row E T i - u * row E (allV V) i
  let b (S : V → Bool) := ∑ j, if S j then d j * H (v,j) else 0
  have hb (i : V) (hi : i ∈ F) (S : V → Bool) : row (full d H) S i = d i * b S := by
    unfold b row
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp [full,hf i v (mem_filter.mp hi).2 j,mul_assoc]
  have hg (i : V) (hi : i ∈ F) : g i = row A T i - q i * u := by
    unfold g u F
    rw [row_sub,rows_compressed,(mem_filter.mp hi).2]
  have hz : ∑ i ∈ F,g i = 0 := by
    rw [sum_congr rfl hg,sum_sub_distrib,← sum_mul]
    change _ - volume q f (f v) * u = 0
    unfold u
    rw [mul_div_cancel₀ _ (weight_pos q hq f v).ne',sub_self]
  have he' (i) (hi : i ∈ F) : g i = e i + d i * (b T - u*(b (allV V)+c)) := by
    unfold e E
    rw [hg i hi,hdef,row_sub,row_sub,hb i hi,hb i hi,row_all]
    ring
  apply (one_sign F d hd g e _ he' hz).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hu.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hu.2)

theorem transfer (A : Mat V) (hn : ∀ p, 0 ≤ A p)
    (d : V → ℝ) (hd : ∀ i, 0 < d i) (q : V → ℝ) (hq : ∀ i, 0 < q i)
    (c : ℝ) (hc : 0 ≤ c) (hdef : ∀ i, q i = degree A i + c*d i)
    (f : V → L) (H : Mat V) (hf : ∀ i j, f i = f j → ∀ k, H (i,k) = H (j,k))
    {E : ℝ} (h : ∀ C, |rect (A-full d H) C| ≤ E) (D : Cut V) :
    |rect (A-compressed A q f) D| ≤ 8*E := by
  apply (rect_l1 _ _).trans
  have hh := sum_le_sum (s := univ) fun a _ => local_error A hn d hd q hq c hc hdef f H hf D.2 a
  have sumFib (x : V → ℝ) : (∑ a, ∑ i ∈ fiber f a, x i) = ∑ i, x i := sum_fiberwise univ f x
  rw [sumFib,← mul_sum,sumFib,sum_add_distrib] at hh
  exact hh.trans (by linarith only [row_l1 _ D.2 h,row_l1 _ (allV V) h])

end GraphRegularity.Positive
