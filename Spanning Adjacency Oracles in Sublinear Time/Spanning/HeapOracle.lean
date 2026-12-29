import Spanning.TimedHeap
import Spanning.PolyOracle

namespace Spanning.RAM
open Sampling Sampling.Machine State
variable {n : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

/-- Timed preprocessing with a concrete persistent dictionary. B is the
largest node address, including the path copies for earlier insertions.
The probability charges both exhausted budgets and every answer error. -/
theorem heap_oracle (I : Input n) (o : Order n) (hn : 2 ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    let T := verticesTried n L R
    let B := (n+L)*(height n+1)
    R ≤ L*(n+1) ∧ B ≤ 6*n*L ∧
    envelope n L R ≤ 64000*n*L^4*(n+1) ∧
    (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε ∧
    failure I o L R j (Nat.le_pow_clog (by decide) n) ε D U B
      (n+L) initial (init I o) (initial_ok I o) nilHeap 0 (2*n) T *
        ((n^96 : ℕ) : ℚ) ≤ 1 := by
  intro L R j D U T B
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have b : B ≤ 6*n*L := by
    have h : height n = L+L := rfl
    exact (Nat.mul_le_mul (show n+L ≤ 2*n by omega)
      (show height n+1 ≤ 3*L by omega)).trans (le_of_eq (by ring))
  obtain ⟨r,e,f,p⟩ := polynomial_oracle I o hn ep es
  refine ⟨r,b,e,f,?_⟩
  have eq := failure_eq (I := I) (z := initial) (m := init I o)
    o L R j (Nat.le_pow_clog (by decide) n) ε D U B (n+L) (initial_ok I o)
    nilHeap 0 (2*n) T (nil_ok (height n)) (by simp [nilHeap,B])
  exact (congrArg (fun a : ℚ => a * ((n^96 : ℕ) : ℚ)) eq).le.trans p

end Spanning.RAM
