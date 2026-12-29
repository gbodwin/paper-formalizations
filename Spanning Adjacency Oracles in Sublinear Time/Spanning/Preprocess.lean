import Spanning.LocalCount
import Spanning.CPUTime

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random Finset
variable {n L R : ℕ}

def preprocess (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  timed I p (15*n+12+first.steps) a

theorem bit_overhead (lp : 0 < L) :
    Port.depth n L R * price (128*L) (L+L) + 1 ≤ 21*bits n L R := by
  have le : price (128*L) (L+L) ≤ 20*((L+L)*(128*L)) := by
    unfold price
    nlinarith
  have pos : 0 < (L+L)*(128*L) := by positivity
  have h : 0 < Port.depth n L R := Nat.succ_pos _
  change _ ≤ 21 * (Port.depth n L R * ((L+L)*(128*L)))
  have u := Nat.mul_le_mul_left (Port.depth n L R) le
  have v := Nat.mul_pos h pos
  linarith

theorem preprocess_spec (hn : 2 ≤ n) (lp : 0 < L) (a : Port.Tape n L R) (I : Input n) :
    (preprocess hn L R a I).1 = (evaluate hn L R a I).1 ∧
    (preprocess hn L R a I).2 ≤ (evaluate hn L R a I).2 + 21*bits n L R := by
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  let p := execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)
  let initial := 15*n+12+first.steps
  obtain ⟨eq,c⟩ := timed_spec I p initial initial 0 (by omega) a
  rw [Nat.zero_add] at c
  exact ⟨eq,c.trans (Nat.add_le_add_left (bit_overhead lp) _)⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

def allowance (n L R : ℕ) := rate L*(2*envelope n L R) + 21*bits n L R

theorem price_bound (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε := by
  intro L R
  have p : 1 ≤ L := Nat.clog_pos (by decide) hn
  have q : (1:K) ≤ (L:K) := by exact_mod_cast p
  have a := (local_count hn ep es).1
  have b := bits_le hn ep es
  unfold allowance
  rw [Nat.cast_add,Nat.cast_mul 21,Nat.cast_ofNat]
  apply (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num : (0:K) ≤ 21))).trans
  have m := pow_le_pow_right₀ q (by decide : 5 ≤ 6)
  have le := mul_le_mul_of_nonneg_left m (show 0 ≤ 82176000*(n:K) by positivity)
  change 82176000*n*(L:K)^5/ε + 21*(32768000*n*(L:K)^6/ε) ≤ _
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ ep.le
  linarith

end Spanning.Memory.CPU
