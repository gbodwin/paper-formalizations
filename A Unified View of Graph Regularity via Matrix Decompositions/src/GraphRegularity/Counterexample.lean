import GraphRegularity.Obstruction
open Finset
noncomputable section
namespace GraphRegularity.Words

theorem numeric {n : ℕ} (hn : 1 < (n:ℝ)) {C : ℝ} (hC : 0 ≤ C)
    {d : Word (n^4) (n^2+1) → ℝ}
    (h : Pseudo (adj (n^4) (n^2+1)) d (n^6)
      (C * total (adj (n^4) (n^2+1)))) : (n:ℝ) ≤ 14 * C := by
  have hp : 0 < (n:ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast hp
  have hq : 1 < ((n^2+1:ℕ):ℝ) := by push_cast; nlinarith
  have ht := obstruction hq (pow_pos hn' 6) h
  push_cast at ht
  have hs : Real.sqrt ((n:ℝ)^6) = (n:ℝ)^3 := by
    rw [show (n:ℝ)^6 = ((n:ℝ)^3)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [show (n:ℝ)^4 * ((n:ℝ)^2 + 1 - 1) = (n:ℝ)^6 by ring,hs] at ht
  have hx : (n:ℝ)^4 ≤ (n:ℝ)^6 :=
    pow_le_pow_right₀ hn.le (by decide)
  apply le_of_mul_le_mul_right _ (pow_pos hp 6)
  linarith only [ht,mul_le_mul_of_nonneg_right hx hC]

def positiveRank {I : Type} [Fintype I] (σ : I → ℝ) (ε : ℝ) :=
  ∑ i with ε < σ i, σ i ^ 2

-- No positive uniform lower constant in r = Θ(ε⁻²) and no finite energy constant work.
-- Even the denominator uses the full ordered edge sum, twice the ordinary edge count.
theorem theorem15_counterexample (C c δ : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ε < δ ∧
      let V := Word (n^4) (n^2+1)
      let A := adj (n^4) (n^2+1)
      (∀ p, A p = 0 ∨ A p = 1) ∧
      (∀ p, A p.swap = A p) ∧ (∀ v, A (v,v) = 0) ∧
      (∀ v, 0 < degree A v) ∧
      (∃ (b : OrthonormalBasis V ℝ (Vec V)) (σ : V → ℝ),
        EigenSystem (input A (degree A)) b σ ∧ positiveRank σ ε ≤ 1) ∧
      (∀ (d : V → ℝ) (r : ℕ), c / ε^2 ≤ r → ¬Pseudo A d r (C * total A)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (1:ℝ) (14*C)) (max (1/c) (1/δ)))
  simp only [max_lt_iff] at hn
  have hn1 := hn.1.1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast hn0
  let ε : ℝ := 1 / (n:ℝ)^4
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε < δ := by
    apply (div_lt_iff₀ (pow_pos hn0 4)).mpr
    have hb := (div_lt_iff₀ hδ).mp hn.2.2
    have hg : (n:ℝ) ≤ (n:ℝ)^4 := by
      simpa using pow_le_pow_right₀ hn1.le (show 1 ≤ 4 by decide)
    nlinarith
  refine ⟨n,ε,hε,hε',binary,symmetric,?_,?_,?_,?_⟩
  · intro v
    let i : Fin (n^4) := ⟨0,pow_pos hn' _⟩
    exact prod_eq_zero (mem_univ i) (by simp [link])
  · intro v
    rw [regular]
    apply pow_pos
    push_cast
    nlinarith
  · let a : Fin (n^2+1) := ⟨0,by omega⟩
    obtain ⟨b,hb⟩ := constant_basis a
    have hq : 2 ≤ ((n^2+1:ℕ):ℝ) := by push_cast; nlinarith
    refine ⟨tensorBasis _ b,spectrum a,eigensystem (by linarith) a b hb,?_⟩
    have he : ε = 1 / (((n^2+1:ℕ):ℝ) - 1)^2 := by
      unfold ε
      push_cast
      ring
    rw [he]
    exact low_positive_rank _ a hq
  · intro d r hr h
    have hx : (n:ℝ)^6 ≤ c / ε^2 := by
      have hh := (div_lt_iff₀ hc).mp hn.2.1
      have hy : 1 ≤ c * (n:ℝ)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left
          (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hc.le]
      unfold ε
      field_simp
      nlinarith
    have hnr : n^6 ≤ r := by exact_mod_cast hx.trans hr
    exact (not_le_of_gt hn.1.2) (numeric hn1 hC (pseudo_mono _ h hnr))

end GraphRegularity.Words
