import PartialEFT.NormalizeDegree
import PartialEFT.AuthorPrune
import PartialEFT.AuthorCount
import PartialEFT.Exponents

namespace PartialEFT.Graph
open Finset
open scoped ENNReal
variable {n w m x k f : ℕ}

theorem split_arithmetic (hk : 0 < k) (hf : 0 < f)
    (half : m ≤ 2*x) (twice : w ≤ 2*n)
    (b : 2*x^k ≤ w * P k (4*f) ^ (k/2) * (4*k*w)^k) :
    m^k ≤ (48*k^2)^k * n^(k+1) * (8*f)^(k/2) := by
  have base : P k (4*f) ≤ (3*k)^2 * (8*f) := by
    unfold P
    have small : k*(4*f)+1 ≤ 5*k*f := by nlinarith [Nat.mul_pos hk hf]
    apply (Nat.mul_le_mul_right _ small).trans
    nlinarith [Nat.zero_le (k^2*f)]
  have p : P k (4*f) ^ (k/2) ≤ (3*k)^k * (8*f)^(k/2) := by
    apply (Nat.pow_le_pow_left base _).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2*(2*x)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left half _)
    _ = 2^k*(2*x^k) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ b
    _ ≤ 2^k*(2*n*((3*k)^k*(8*f)^(k/2))*(4*k*(2*n))^k) := by gcongr
    _ = _ := by
      rw [pow_succ n, show (48 : ℕ) = 2 * 3 * 4 * 2 by decide]
      simp only [mul_pow]
      ring

variable {V E : Type} [Fintype V] [Fintype E]

/-- Theorem 4.1, using both-role pruning, equitable splits and direct expectation.
The factor 8 in Size is a constant in the edge bound only. -/
theorem theorem41_split [LinearOrder E] {G : Graph V E} {H : Finset E}
    {B : Finset (E × E)} (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f)
    (strong : G.Strong H B (2*k)) (budget : B.card ≤ H.card*f) :
    Size (Fintype.card V) H.card k (8*f) := by
  classical
  obtain ⟨D,C,half,h,b,_,loc⟩ := prune_both strong hf budget
  by_cases sparse : H.card ≤ 32*k*Fintype.card V*(8*f)
  · exact Or.inl sparse
  have dense : 16*(k*(2*Fintype.card V))*(4*f) ≤ D.card := by
    rw [show 32*k*Fintype.card V*(8*f) = 2*(16*(k*(2*Fintype.card V))*(4*f)) by ring] at sparse
    omega
  have base : Fintype.card V ≤ 2*D.card := by
    have le := (Nat.mul_le_mul_right (Fintype.card V) (Nat.mul_le_mul_left 32 hk))
    have boost := Nat.le_mul_of_pos_right (32*k*Fintype.card V) (by omega : 0 < 8*f)
    omega
  obtain ⟨W,fw,dw,J,_,l,u,j,_⟩ := G.degree_normalization D hn base h
  have d : 16*(k*Fintype.card W)*(4*f) ≤ D.card := by
    apply le_trans _ dense
    gcongr
  exact Or.inr (split_arithmetic hk hf half u
    (direct_combine (hn.trans_le l) hk (by omega : 0 < 4*f) j b loc d))

/-- The same input, stretch, failure budget and executable list scan as both.
Both edge bounds here use the splitting proof. -/
theorem both_split [LinearOrder V] (G : Graph V E) (weight : E → ℝ≥0∞)
    (A : List V) (L : List E) (all : A.toFinset = univ)
    (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f) :
    letI := weightOrder weight
    let n := Fintype.card V
    let H := greedy (G.test₁ weight f (2*k-1)) L.toFinset
    let z := Meter.execute G A L k f
    G.EFT weight L.toFinset H f (2*k-1) ∧ Printed n H.card k f 8 ∧
    G.EFT weight L.toFinset z.1.toFinset f (2*k-1) ∧ Printed n z.1.length k f (16*k) ∧
    z.1.Nodup ∧ z.2 ≤ 64*(A.length+L.length+1)^6 := by
  let _ := weightOrder weight
  have hw := sorted weight
  obtain ⟨stretch,_,strong,budget⟩ := G.lemma31 hw f hk L.toFinset
  have exactSize := theorem41_split hn hk hf strong budget
  let r := 2*k-1
  have spec : G.Spec weight f r (r*f) (G.gate r f) := by
    constructor
    · intro H e _
      exact (G.decideCut_spec e r H f).1
    · intro H e lt a F hF s t l
      obtain ⟨p,h,len⟩ := (G.decideCut_spec e r H f).2 a F hF
      exact follow l _ (cheap hw lt h len)
  obtain ⟨h,_,b,c⟩ := correctness (by unfold r; omega : 0 < r) spec L.toFinset
  rw [show r+1 = 2*k by unfold r; omega] at b
  have size := theorem41_split hn hk (Nat.mul_pos (by unfold r; omega) hf) b c
  have factor : 8*(r*f) ≤ 16*k*f := by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold r
    omega
  have work := (Meter.execute_cost G A L k f all).trans (Meter.degree_six _ _)
  simp only [Meter.execute_value G A L k f all,sort_toFinset,length_sort,sort_nodup,run,agrees]
  exact ⟨stretch,printed (by decide : 0 < 8) le_rfl exactSize,h,
    printed (by omega : 0 < 16*k) factor size,trivial,work⟩

end PartialEFT.Graph
