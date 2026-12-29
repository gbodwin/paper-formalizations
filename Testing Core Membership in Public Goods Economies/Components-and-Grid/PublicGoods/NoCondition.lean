import PublicGoods.GridTest
set_option autoImplicit false
open Set
namespace PublicGoods.Grid
open Economy
variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {E : Economy ι} {a : Vec ι} {q : Probe ι} {ε : ℝ}

theorem with_slack {k : ℕ} {τ : ℝ} (hq : Accurate E a k τ q) (hk : 0 < k)
    (he : 1/(k:ℝ) + τ ≤ ε) :
    (decideGap q k).1 ≤ Fintype.card ι * k + 1 ∧ Sound E a k ε (decideGap q k).2 := by
  have hkp : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply decide_spec (δ := 1/(k:ℝ)) _ hk (by positivity) (div_le_one_of_le₀ hkp (by positivity)) le_rfl
  intro d hd i
  exact ⟨(hq d hd i).1,fun hf => by linarith [(hq d hd i).2 hf]⟩

omit [LinearOrder ι] in
theorem reciprocal {η : ℝ} (hp : 0 < η) :
    0 < ⌈1/η⌉₊ ∧ 1/(⌈1/η⌉₊:ℝ) ≤ η := by
  have hn : 0 < ⌈1/η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  exact ⟨hn,(div_le_iff₀ (by positivity : 0 < (⌈1/η⌉₊:ℝ))).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hp).mp (Nat.le_ceil _))⟩

theorem exact_values (E : Economy ι) (a : Vec ι) (he : 0 < ε)
    (hq : ∀ d, (∀ i, d i ≤ ⌈1/ε⌉₊) → ∀ i, q d i = true ↔
      E.u a i < E.u (grid ⌈1/ε⌉₊ d) i) :
    (decideGap q ⌈1/ε⌉₊).1 ≤ Fintype.card ι * ⌈1/ε⌉₊ + 1 ∧
    Sound E a ⌈1/ε⌉₊ ε (decideGap q ⌈1/ε⌉₊).2 := by
  obtain ⟨hk,hu⟩ := reciprocal he
  apply with_slack (τ := 0) _ hk (by linarith)
  intro d hd i
  refine ⟨(hq d hd i).mp,fun hf => ?_⟩
  rw [add_zero]
  exact le_of_not_gt fun hh => Bool.false_ne_true (hf.symm.trans ((hq d hd i).mpr hh))

/-- Each level measurement, including the stored baseline, may err by ε/8. -/
theorem noisy_values (E : Economy ι) (a : Vec ι) (he : 0 < ε)
    (ref : Vec ι) (r : (ι → ℕ) → Vec ι)
    (h0 : ∀ i, |ref i - E.u a i| ≤ ε/8)
    (h1 : ∀ d, (∀ i, d i ≤ ⌈2/ε⌉₊) → ∀ i, |r d i - E.u (grid ⌈2/ε⌉₊ d) i| ≤ ε/8)
    (hq : ∀ d i, q d i = true ↔ ref i + ε/4 < r d i) :
    (decideGap q ⌈2/ε⌉₊).1 ≤ Fintype.card ι * ⌈2/ε⌉₊ + 1 ∧
    Sound E a ⌈2/ε⌉₊ ε (decideGap q ⌈2/ε⌉₊).2 := by
  have hh := reciprocal (half_pos he)
  rw [show 1/(ε/2) = 2/ε by field_simp] at hh
  apply with_slack (τ := ε/2) _ hh.1 (by linarith [hh.2])
  intro d hd i
  obtain ⟨hlo,hhi⟩ := abs_le.mp (h0 i)
  obtain ⟨hlo',hhi'⟩ := abs_le.mp (h1 d hd i)
  constructor
  · intro hp;linarith [(hq d i).mp hp]
  intro hn
  have ht : ¬ ref i + ε/4 < r d i := fun h => Bool.false_ne_true (hn.symm.trans ((hq d i).mpr h))
  linarith
end PublicGoods.Grid
