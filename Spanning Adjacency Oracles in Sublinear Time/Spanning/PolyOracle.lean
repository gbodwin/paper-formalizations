import Spanning.Precision

namespace Spanning.Sampling.Machine
open State
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {n : ℕ} {ε : K}

open Classical in
theorem polynomial_oracle (I : Input n) (o : Order n) (hn : 2 ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    let T := verticesTried n L R
    R ≤ L*(n+1) ∧
    envelope n L R ≤ 64000*n*L^4*(n+1) ∧
    (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε ∧
    timed I o L R j (Nat.le_pow_clog (by decide) n) (fun x => ¬goodOutput I ε D U x)
      (n+L) initial (init I o) (initial_ok I o) 0 (2*n) T *
        ((n^96 : ℕ) : ℚ) ≤ 1 := by
  intro L R j D U T
  obtain ⟨p,h⟩ := resolution_range hn ep es
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have rp : 0 < R := Nat.ceil_pos.mpr (div_pos (by exact_mod_cast lp) p)
  have lim : R ≤ L*(n+1) := counter_limit ep n L
  obtain ⟨env,success⟩ := bounded_oracle I o hn p h
  refine ⟨lim,?_,env.trans ?_,?_⟩
  · exact (envelope_nat hn rp).trans
      ((Nat.mul_le_mul_left _ lim).trans (le_of_eq (by ring)))
  · apply div_le_div_of_nonneg_left _ ep (le_max_left ..)
    positivity
  · have hgood : ∀ x, goodOutput I (resolution ε n) D U x ↔ goodOutput I ε D U x := by
      intro x
      simp only [goodOutput,resolution_size ep]
    change timed I o L R j (Nat.le_pow_clog (by decide) n)
        (fun x => ¬goodOutput I (resolution ε n) D U x)
        (n+L) initial (init I o) (initial_ok I o) 0 (2*n) T *
        ((n^96 : ℕ) : ℚ) ≤ 1 at success
    simpa only [hgood] using success

end Spanning.Sampling.Machine
