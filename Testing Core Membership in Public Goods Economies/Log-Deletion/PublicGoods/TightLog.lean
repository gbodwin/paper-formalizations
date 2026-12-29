import PublicGoods.LogRows
set_option autoImplicit false
noncomputable section
open Set Real Filter Topology
open scoped Classical
namespace PublicGoods.Scale
variable {ι : Type} [Fintype ι] [Nonempty ι] {E : Economy ι} {x z : Vec ι} {d : ℝ}

theorem Best.shift (h : Best E x d z) (k : ι) (hk : ∀ i, z i ≤ z k) :
    ∃ y, Best E x d y ∧ y k = 0 := by
  let y : Vec ι := fun i => z i - z k
  have hl : z k ≤ 0 := h.1.2 k
  have hy : y ∈ window ι d := ⟨fun i => (h.1.1 i).trans (show z i ≤ z i - z k by linarith),
    fun i => sub_nonpos.mpr (hk i)⟩
  have he : pay E x d y = pay E x d z := by
    ext i
    have he : row x d y i = row x d z i := by ext j; simp [row,y]
    simp [pay,he]
  refine ⟨y,⟨hy,fun w hw => ?_⟩,sub_self _⟩
  change val E x d w ≤ val E x d y
  unfold val
  rw [he]
  exact h.2 hw

theorem Best.tight (h : Best E x d z) (hx : x ∈ Box) (hp : ∀ i, 0 < x i)
    (hd : 0 < d) (i : ι) (hi : log d < z i) : pay E x d z i ≤ val E x d z := by
  by_contra! hh
  let f := fun r : ℝ => fun j => if j = i then r else z j
  have hc : Continuous f := by
    apply continuous_pi;intro j
    by_cases hj : j = i <;> simp [f,hj,continuous_id',continuous_const]
  have he : f (z i) = z := by ext j;by_cases hji : j = i <;> simp [f,hji]
  have ht : Tendsto f (𝓝[<] z i) (𝓝 z) := by
    simpa only [he] using (hc.continuousWithinAt (x := z i) (s := Iio (z i))).tendsto
  have ev : ∀ᶠ r in 𝓝[<] z i, f r ∈ window ι d ∧ r < z i := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hi)] with r hr hr'
    have hu : r < z i := hr
    have h0 : log d < r := hr'
    refine ⟨⟨?_,?_⟩,hu⟩ <;> intro j <;> by_cases hj : j = i
    · simpa [f,hj] using h0.le
    · simpa [f,hj] using h.1.1 j
    · simpa [f,hj] using hu.le.trans (h.1.2 i)
    simpa [f,hj] using h.1.2 j
  have hw := (pay_cont E hx hd i z h.1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,ev.mono fun _ hr => hr.1⟩)
  obtain ⟨r,⟨hr,hl⟩,he'⟩ := (ev.and (hw.eventually (lt_mem_nhds hh))).exists
  apply (show val E x d (f r) ≤ val E x d z from h.2 hr).not_gt
  apply lt_val.mpr
  intro j
  by_cases hj : j = i
  · subst j;exact he'
  have hi' : row x d z j i < row x d (f r) j i := by
    simp only [row,f,ite_eq_left rfl,ite_eq_right hj]
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left (mul_lt_mul_of_pos_left
        (exp_lt_exp.mpr (sub_lt_sub_right hl _)) hd) _) (hp i)
  have heq (l : ι) (hl : l ≠ i) : row x d z j l = row x d (f r) j l := by simp [row,f,hj,hl]
  have lt : row x d z j < row x d (f r) j := by
    refine ⟨fun l => ?_,fun hle => hi'.not_ge (hle i)⟩
    by_cases hli : l = i
    · subst l; exact hi'.le
    exact (heq _ hli).le
  exact (val_le j).trans_lt (sub_lt_sub_right
    (E.ext (row_box hx hd h.1 j) (row_box hx hd hr j) lt j (heq _ hj)) _)

theorem nonpos (hx : x ∈ Box) (hd : 0 < d) (hz : z ∈ window ι d)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    val E x d z ≤ 0 := by
  by_contra! hh
  let y : Vec ι := fun j => x j * (1-d*exp (z j))
  have he (i : ι) : y = exp (z i) • row x d z i + (1-exp (z i)) • x := by
    ext j
    simp only [y,row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,exp_sub]
    field_simp
    ring
  have hy : y ∈ Icc 0 x := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [he i]
    exact (convex_Icc _ _) (row_le hx hd hz i) ⟨hx.1,le_rfl⟩ (exp_pos _).le
      (sub_nonneg.mpr (levels hd hz i).2) (by ring)
  apply hn y hy
  intro i
  have hg : E.u x i < E.u (row x d z i) i := sub_pos.mp (lt_val.mp hh i)
  rw [he i]
  refine lt_of_lt_of_le ?_ ((E.conc i).2 (row_box hx hd hz i) hx (exp_pos _).le
    (sub_nonneg.mpr (levels hd hz i).2) (by ring))
  simp only [smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left hg (exp_pos (z i))]
end PublicGoods.Scale
