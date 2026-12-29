import SymChoose
import SymValue
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
open Algorithmic Calibration
variable {G : Graph (Fin n)} {s : ℕ} {q : OracleQ n}
theorem accurate [NeZero n] (hg : pack A = G.adj) (hA : WL.Sized k A)
    (ht : Bits k (target A a C ε:ℝ)) (he : 0 < (ε:ℝ)) (ha : 1 ≤ (a:ℝ)) (hc : 1 ≤ (C:ℝ))
    (hs : 1 / (ε:ℝ)^2 ≤ (a:ℝ) * s)
    (pr : ∃ d, Pseudo G.adj d s ((C:ℝ) * W G)) (hk : 0 < κ)
    (hq : CutGuarantee q κ) (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M) (U : ℕ) :
    SignedGuarantee G (Machine.output (selected q κ U hA ht ε)) κ a C ε := by
  have eq := target_eq hg a C ε
  have ha' := zero_lt_one.trans_le ha
  have hc' := zero_lt_one.trans_le hc
  have active : 0 < target A a C ε ∧ ε ≤ 1 ↔ 0 < W G ∧ (ε:ℝ) ≤ 1 := by
    have t : 0 < (target A a C ε:ℝ) ↔ 0 < W G := by
      rw [eq,tolerance,mul_pos_iff_of_pos_left (by norm_num),
        mul_pos_iff_of_pos_left (by positivity),mul_pos_iff_of_pos_left hc']
    exact and_congr (by exact_mod_cast t) (by norm_cast)
  unfold selected
  split
  next ok =>
    have hp : 0 < (target A a C ε:ℝ) := by exact_mod_cast ok.1
    obtain ⟨hw,hu⟩ := active.mp ok
    obtain ⟨d,h⟩ := pr
    obtain ⟨hr,len,cal⟩ := usable_prefix G he ha hc hs hu
    rw [← hg] at h
    rw [← eq] at cal
    obtain ⟨_,_,_,_,hd,_,_,bound,err,_⟩ := fullCorrect U hA ht hp hk hq
    have short := fullShort U hA ht hp hk hq vec hr (pseudo_mono _ h (min_le_left _ _)) cal
    apply package G hd
    · apply (Nat.cast_le.mpr short).trans
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left len
        (by positivity : (0:ℝ) ≤ 4 * (L κ:ℝ)^2)).trans_eq (by ring)
    · intro i
      apply (bound i).trans
      apply max_le
      · rw [eq]
        unfold tolerance
        calc
          _ = (ε:ℝ) * (8*a*C*W G) := by ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) hu
      · rw [hg]
        apply (abs_total G).trans
        apply mul_le_mul_of_nonneg_right _ hw.le
        exact (show (2:ℝ) ≤ 8 by norm_num).trans
          ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 8) ha).trans
            (le_mul_of_one_le_right (by positivity) hc))
    · intro B
      rw [← hg]
      exact (err B).trans_eq (by rw [eq];ring)
  next h =>
    have t : Machine.output (empty n) = emptyList (Fin n) := by
      unfold Machine.output empty emptyList
      congr 1
      · funext i; simp [pack]
      · funext i; exact Fin.elim0 i
    rw [t]
    exact zero_list G he ha hc hk (mt active.mpr h)
end GraphRegularity.Gate.Trial.Symmetric
