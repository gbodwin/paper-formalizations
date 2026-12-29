import PublicGoods.Tester
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a : Vec ι} {ε K : ℝ}

def Far (E : Economy ι) (a : Vec ι) (ε : ℝ) :=
  ∃ (C : Set ι) (b : Vec ι), C.Nonempty ∧ b ∈ Box ∧ Supported C b ∧
    ∀ i ∈ C, E.u a i + ε < E.u b i

/-- Only gains from reducing the agent's own action need a modulus. -/
def CostBound (E : Economy ι) (K : ℝ) :=
  ∀ x ∈ Box, ∀ y ∈ Box, ∀ i, y i ≤ x i → (∀ j, j ≠ i → y j = x j) →
    E.u y i ≤ E.u x i + K * (x i - y i)

def Cover (E : Economy ι) (a : Vec ι) (ε : ℝ) (x : Vec ι) :=
  ∀ (C : Set ι) (b : Vec ι), C.Nonempty → b ∈ Box → Supported C b →
    (∀ i ∈ C, E.u a i + ε < E.u b i) → b ≤ x ∧ ∀ i ∈ C, 0 < x i

theorem cover_step (hK : E.CostBound K) (hk : 0 < K) {x y : Vec ι}
    (hx : x ∈ Box) (hy : y ∈ Box) (h : E.Cover a ε x) (i : ι)
    (hd : K * (x i - y i) ≤ ε) (he : ∀ j, j ≠ i → y j = x j)
    (hu : E.u x i ≤ E.u a i) : E.Cover a ε y := by
  intro C b hn hb hs hg
  obtain ⟨hb',hp⟩ := h C b hn hb hs hg
  have hi (hi : i ∈ C) : b i < y i := by
    by_contra! hl
    let z := fun j => if j = i then b j else x j
    have hle' : b ≤ z := by
      intro j
      by_cases hj : j = i
      · simp [z,hj]
      simpa [z,hj] using hb' j
    have hz : z ∈ Box := by
      refine ⟨hb.1.trans hle',fun j => ?_⟩
      by_cases hj : j = i
      · simpa [z,hj] using hb.2 j
      simpa [z,hj] using hx.2 j
    have hzi : z i = b i := by simp [z]
    have h1 := E.own_mono hb hz hle' i hzi.symm
    have h2 := hK x hx z hz i (hzi.le.trans (hb' i)) (fun j hj => by simp [z,hj])
    rw [hzi] at h2
    linarith [hg i hi, mul_le_mul_of_nonneg_left hl hk.le]
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      by_cases hic : i ∈ C
      · exact (hi hic).le
      exact (hs i hic).le.trans (hy.1 i)
    rw [he j hj]; exact hb' j
  intro j hj
  by_cases heq : j = i
  · subst j; exact (hb.1 i).trans_lt (hi hj)
  rw [he j heq]; exact hp j hj

def grid (k : ℕ) (d : ι → ℕ) : Vec ι := fun i => (d i : ℝ) / k
def down (d : ι → ℕ) (i : ι) := fun j => if j = i then d j - 1 else d j

omit [Fintype ι] in
theorem grid_box {k : ℕ} (hk : 0 < k) {d : ι → ℕ} (hd : ∀ j, d j ≤ k) : grid k d ∈ Box := by
  constructor
  · intro i; change (0:ℝ) ≤ d i / (k : ℝ); positivity
  intro i
  exact (div_le_one (by positivity : 0 < (k:ℝ))).mpr (by exact_mod_cast hd i)

theorem down_sum (d : ι → ℕ) (i : ι) (hi : 0 < d i) :
    (∑ j, down d i j) + 1 = ∑ j, d j := by
  have he (j : ι) : down d i j + (if j = i then 1 else 0) = d j := by
    by_cases hj : j = i
    · subst j; simp [down,Nat.sub_add_cancel hi]
    simp [down,hj]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  simpa [Finset.sum_add_distrib] using hh

inductive GapVerdict (E : Economy ι) (a : Vec ι) (ε : ℝ)
  | accept (proof : ¬ E.Far a ε)
  | reject (C : Set ι) (x : Vec ι) (proof : E.Blocks a C x)

structure ApproxRun (E : Economy ι) (a : Vec ι) (ε : ℝ) (budget : ℕ) where
  result : E.GapVerdict a ε
  rounds : ℕ
  bound : rounds ≤ budget

def sweep (E : Economy ι) (a : Vec ι) (ε K : ℝ) (hK : E.CostBound K) (hkp : 0 < K)
    (k : ℕ) (hk : 0 < k) (he : K / k ≤ ε) (d : ι → ℕ) (hd : ∀ i, d i ≤ k)
    (h : E.Cover a ε (grid k d)) : E.ApproxRun a ε ((∑ i, d i) + 1) := by
  have hx := grid_box hk hd
  by_cases hs : ∃ i, 0 < d i ∧ E.u (grid k d) i ≤ E.u a i
  · let i := hs.choose
    have hi : 0 < d i := hs.choose_spec.1
    have hd' : ∀ j, down d i j ≤ k := by
      intro j; unfold down; split <;> exact le_trans (by first | exact Nat.sub_le _ _ | exact le_rfl) (hd j)
    have hit : grid k (down d i) i = grid k d i - 1/k := by
      simp [grid,down,Nat.cast_sub hi,sub_div]
    have hc : E.Cover a ε (grid k (down d i)) := by
      apply cover_step hK hkp hx (grid_box hk hd') h i
      · rw [hit,sub_sub_cancel,← mul_div_assoc,mul_one]; exact he
      · intro j hj; simp [grid,down,hj]
      exact hs.choose_spec.2
    let next := sweep E a ε K hK hkp k hk he (down d i) hd' hc
    exact ⟨next.result,next.rounds + 1,Nat.add_le_add_right
      (next.bound.trans (down_sum d i hi).le) 1⟩
  by_cases hn : ∃ i, 0 < d i
  · refine ⟨.reject {i | 0 < d i} (grid k d) ⟨hn,hx,?_,?_⟩,1,by omega⟩
    · intro i hi
      have hz : d i = 0 := Nat.eq_zero_of_not_pos hi
      simp [grid,hz]
    exact fun i hi => lt_of_not_ge fun hu => hs ⟨i,hi,hu⟩
  refine ⟨.accept ?_,1,by omega⟩
  rintro ⟨C,b,hc,hb,hb',hg⟩
  obtain ⟨i,hi⟩ := hc
  have hh := (h C b ⟨i,hi⟩ hb hb' hg).2 i hi
  have hz : d i = 0 := Nat.eq_zero_of_not_pos fun hl => hn ⟨i,hl⟩
  simp [grid,hz] at hh
termination_by ∑ i, d i
decreasing_by
  exact lt_of_lt_of_eq (Nat.lt_succ_self _) (down_sum d i hi)

def approximate (E : Economy ι) (a : Vec ι) (ε K : ℝ) (hε : 0 < ε) (hkp : 0 < K)
    (hK : E.CostBound K) : E.ApproxRun a ε (Fintype.card ι * ⌈K/ε⌉₊ + 1) := by
  let k := ⌈K/ε⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have he : K / k ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr
    rw [mul_comm]; exact (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hc : E.Cover a ε (grid k (fun _ => k)) := by
    have heq : grid k (fun _ : ι => k) = 1 := by
      ext; simp [grid, hk.ne']
    rw [heq]
    exact fun _ _ _ hb _ _ => ⟨hb.2,fun _ _ => zero_lt_one⟩
  let r := sweep E a ε K hK hkp k hk he (fun _ => k) (fun _ => le_rfl) hc
  exact ⟨r.result,r.rounds,r.bound.trans (by simp [k])⟩

end PublicGoods.Economy
