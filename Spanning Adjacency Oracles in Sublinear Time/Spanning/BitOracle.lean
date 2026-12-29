import Spanning.BitDice
import Spanning.FairOracle

namespace Spanning.Random
open Sampling Sampling.Machine State
variable {n : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

def bits (n L R : ℕ) :=
  (5*verticesTried n L R+1)*((L+L)*(128*L))

theorem bits_le (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε := by
  intro L R
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have before : 1 ≤ (n+L)*L := Nat.mul_pos (by omega) lp
  have x : 5*verticesTried n L R ≤ verticesTried n L R*(2*L+5) := by
    rw [Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have alloc : 5*verticesTried n L R+1 ≤ envelope n L R := by
    unfold envelope
    omega
  obtain ⟨p,s⟩ := resolution_range hn ep es
  have y : (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε :=
    (envelope_field hn p s).trans
      (div_le_div_of_nonneg_left (by positivity) ep (le_max_left ..))
  rw [bits,Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr alloc).trans y) (Nat.cast_nonneg _))
  push_cast
  exact le_of_eq (by ring)

def error (I : Input n) (ε : K) (D U B : ℕ) : Option (Result n) → Prop
| none => True
| some y => ¬RAM.good I ε D U B y.code y.draws y.changes

open Classical in
omit [FloorSemiring K] [IsStrictOrderedRing K] in
theorem indicator (I : Input n) (ε : K) (D U B : ℕ) :
    (fun a => if error I ε D U B a then (1:ℚ) else 0) = loss I ε D U B := by
  funext a
  cases a with
  | none => exact ite_eq_left (by trivial : error I ε D U B none)
  | some y =>
    by_cases h : error I ε D U B (some y)
    · rw [ite_eq_left h,loss]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right h,loss]
      exact (ite_eq_right h).symm

open Classical in
theorem bit_oracle (I : Input n) (o : Order n) (hn : 2 ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    let T := verticesTried n L R
    let B := (n+L)*(height n+1)
    let P := execute I o L R j (n+L) 0 (init I o) RAM.nilHeap 0 (2*n) T
    let F := boolean (128*L) P
    BitCost F (bits n L R) ∧
    (bits n L R : K) ≤ 32768000*n*(L:K)^6/ε ∧
    B ≤ 6*n*L ∧
    (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε ∧
    Dice.prob (error I ε D U B) F * ((n^95:ℕ) : ℚ) ≤ 1 := by
  intro L R j D U T B P F
  obtain ⟨_,h,_,f,b,p⟩ := fair_oracle I o hn ep es
  refine ⟨bit_cost _ b,bits_le hn ep es,h,f,?_⟩
  unfold F
  rw [bit_law _ _ (by trivial),indicator]
  exact p

end Spanning.Random
