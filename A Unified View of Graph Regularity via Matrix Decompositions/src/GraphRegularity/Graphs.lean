import GraphRegularity.Averaging
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity
variable {V L : Type} [Fintype V] [Fintype L]

theorem round_one (a x : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ S : V → Bool, |∑ i, a i * x i| ≤ |∑ i, if S i then a i else 0| := by
  rcases le_total 0 (∑ i, a i * x i) with hp|hp
  · rw [abs_of_nonneg hp]
    refine ⟨fun i => decide (0 ≤ a i), le_trans ?_ (le_abs_self _)⟩
    apply sum_le_sum
    intro i _
    by_cases hi : 0 ≤ a i
    · simpa [hi] using mul_le_of_le_one_right hi (hx i).2
    · simpa [hi] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hi) (hx i).1
  · rw [abs_of_nonpos hp]
    refine ⟨fun i => decide (a i ≤ 0), le_trans (neg_le_neg ?_) (neg_le_abs _)⟩
    apply sum_le_sum
    intro i _
    by_cases hi : a i ≤ 0
    · simpa [hi] using mul_le_mul_of_nonpos_left (hx i).2 hi
    · simpa [hi] using mul_nonneg (le_of_not_ge hi) (hx i).1

theorem round_two (A : Mat V) (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∃ C, |∑ p, A p * x p.1 * y p.2| ≤ |rect A C| := by
  obtain ⟨S,hS⟩ := round_one (fun i => ∑ j, A (i,j) * y j) x hx
  obtain ⟨T,hT⟩ := round_one (fun j => ∑ i, if S i then A (i,j) else 0) y hy
  refine ⟨(S,T), ?_⟩
  rw [Fintype.sum_prod_type,rect,Fintype.sum_prod_type]
  calc
    _ = |∑ i, (∑ j, A (i,j) * y j) * x i| := by
      simp_rw [sum_mul, mul_right_comm _ (x _)]
    _ ≤ _ := hS
    _ = |∑ j, (∑ i, if S i then A (i,j) else 0) * y j| := by
      simp_rw [sum_mul,ite_mul,zero_mul]
      rw [sum_comm (f := fun j i => if S i then A (i,j) * y j else 0)]
      simp_rw [sum_ite_irrel,sum_const_zero]
    _ ≤ _ := hT
    _ = _ := by
      have move (j : V) : (if T j then ∑ i, if S i then A (i,j) else 0 else 0) =
          ∑ i, if T j then (if S i then A (i,j) else 0) else 0 := by split <;> simp_all only [sum_const_zero]
      simp_rw [move]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      cases h : S i <;> cases g : T j <;> simp [inside,h,g]

theorem rect_sub (A B : Mat V) (C : Cut V) :
    rect (A - B) C = rect A C - rect B C := by
  unfold rect
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split <;> simp

def allCells (f : V → L) (b : L × L) : Cut V :=
  (fun i => decide (f i = b.1),fun j => decide (f j = b.2))

omit [Fintype L] [Fintype V] in
theorem cells_within (f : V → L) : Within f (allCells f) := by
  intro b p h
  simp [allCells,inside] at h
  exact Prod.ext h.1 h.2

theorem averaged_tests (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v) (f : V → L)
    {C : L × L → Cut V} (hC : Within f C) :
    tests (full d (averaged A d f)) C ≤ tests A (allCells f) := by
  apply (tests_le _ hC).trans
  rw [← sum_fiberwise univ (block f)]
  apply sum_le_sum
  intro b _
  have he : rect A (allCells f b) = ∑ p ∈ cell f b, A p := by
    rcases b with ⟨u,v⟩
    simp [rect,cell,allCells,inside,sum_filter]
  rw [he]
  calc
    _ = weight d f b * |density A d f b| := by
      rw [weight,sum_mul]
      apply sum_congr rfl
      intro p hp
      have hb : block f p = b := (mem_filter.mp hp).2
      rw [full,averaged,hb,abs_mul,abs_of_pos (mul_pos (hd _) (hd _)),root_sq hd]
    _ ≤ _ := by
      have hw := weight_nonneg d f b
      rw [density,abs_div,abs_of_nonneg hw]
      rcases hw.eq_or_lt with hu|hu
      · rw [← hu,zero_mul]; exact abs_nonneg _
      · rw [mul_div_cancel₀ _ hu.ne']

def ConstantOn (f : V → L) (H : Graph V) : Prop :=
  ∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 → H.edge p = H.edge q

omit [Fintype L] in
theorem coarse_constant (G : Graph V) (f : V → L) {d : V → ℝ} (hd : ∀ v, 0 < d v) :
    ConstantOn f (G.coarse f hd) := by
  intro p q hp hq
  change density _ _ _ (block f p) = density _ _ _ (block f q)
  rw [block,block,hp,hq]

theorem weak_graph (G : Graph V) {d : V → ℝ} {r : ℕ} {B : ℝ} (hr : 0 < r)
    (h : Pseudo G.adj d r B) :
    ∃ i < r, ∃ (f : V → Label i) (H : Graph V), H.node = d ∧ ConstantOn f H ∧
    ∀ C, |rect (G.adj - H.adj) C| * Real.sqrt r ≤ 2 * B := by
  obtain ⟨i,hi,f,hf,he⟩ := theorem11 G.adj hr h
  refine ⟨i,hi,f,G.coarse f h.1,rfl,coarse_constant G f h.1,fun C => ?_⟩
  let E := G.adj - full d (output G.adj d i)
  change |rect (G.adj - full d (averaged G.adj d f)) C| * _ ≤ _
  rw [average_identity G.adj f h.1 hf,rect_sub,transfer E f h.1 C]
  obtain ⟨D,hD⟩ := round_two E (fun v => frac d f C.1 (f v)) (fun v => frac d f C.2 (f v))
    (fun v => frac_bounds f h.1 C.1 _) (fun v => frac_bounds f h.1 C.2 _)
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.sqrt_nonneg _)).trans
  rw [add_mul,two_mul]
  exact add_le_add (he C) ((mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)).trans (he D))

theorem strong_graph (G : Graph V) {d : V → ℝ} {k : ℕ} {B : ℝ} (hk : 0 < k)
    (h : Pseudo G.adj d (tower k k) B) :
    ∃ i ≤ tower k k, ∃ (f : V → Label i) (H : Graph V), H.node = d ∧ ConstantOn f H ∧
    ∀ C, Within f C → tests (G.adj - H.adj) C * Real.sqrt k ≤ 4 * B := by
  obtain ⟨i,hi,f,hf,he⟩ := theorem12 G.adj hk h
  refine ⟨i,hi,f,G.coarse f h.1,rfl,coarse_constant G f h.1,fun C hC => ?_⟩
  let E := G.adj - full d (output G.adj d i)
  let Y := full d (averaged E d f)
  change tests (G.adj - full d (averaged G.adj d f)) C * _ ≤ _
  rw [average_identity G.adj f h.1 hf]
  have ht : tests (E - Y) C ≤ tests E C + tests Y C := by
    unfold tests
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    rw [rect_sub]
    exact abs_sub _ _
  apply (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)).trans
  rw [add_mul,show 4 * B = 2 * B + 2 * B by ring]
  exact add_le_add (he C hC)
    ((mul_le_mul_of_nonneg_right (averaged_tests E h.1 f hC) (Real.sqrt_nonneg _)).trans
      (he _ (cells_within f)))

end GraphRegularity
