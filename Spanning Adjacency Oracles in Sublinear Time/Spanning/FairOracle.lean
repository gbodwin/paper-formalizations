import Spanning.MachineCost

/-! Fair-bit guarantee for both interfaces of the single spanning oracle.
The remaining cost issue is the instruction-level implementation of the
nonrandom store operations. -/
namespace Spanning.Random
open Sampling Sampling.Machine State
variable {n : ℕ}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

theorem fair_oracle (I : Input n) (o : Order n) (hn : 2 ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    let T := verticesTried n L R
    let B := (n+L)*(height n+1)
    let P := execute I o L R j (n+L) 0 (init I o) RAM.nilHeap 0 (2*n) T
    R ≤ L*(n+1) ∧ B ≤ 6*n*L ∧
    envelope n L R ≤ 64000*n*L^4*(n+1) ∧
    (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε ∧
    Program.budget (L+L) P (5*T+1) ∧
    Program.compiled (loss I ε D U B) (128*L) P * ((n^95:ℕ) : ℚ) ≤ 1 := by
  intro L R j D U T B P
  obtain ⟨r,h,e,f,g⟩ := RAM.heap_oracle I o hn ep es
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have rp : 0 < R :=
    Nat.ceil_pos.mpr (div_pos (by exact_mod_cast lp) (resolution_range hn ep es).1)
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have v : Machine.Valid (init I o) I (initial : RunState (Vertex n)).cur (initial : RunState (Vertex n)).b :=
    initial_ok I o
  have depth : Program.budget (L+L) P (5*T+1) :=
    execute_cost (z := initial) o L R j large (n+L) v RAM.nilHeap 0 (2*n) T
  refine ⟨r,h,e,f,depth,?_⟩
  let l := loss I ε D U B
  have pos : ∀ x, 0 ≤ l x := by
    intro x
    cases x with
    | none => exact zero_le_one
    | some y =>
      rw [show l = loss I ε D U B from rfl,loss]
      split <;> norm_num
  have a : Program.ideal l P * ((n^96:ℕ) : ℚ) ≤ 1 := by
    have eq := execute_law (z := initial) o L R j large ε D U B (n+L) v RAM.nilHeap 0 (2*n) T
    exact (congrArg (fun x : ℚ => x*((n^96:ℕ):ℚ)) eq).le.trans g
  have diff := bit_slack hn (depth_power hn rp r)
  have c := mul_le_mul_of_nonneg_right (Program.compare pos (128*L) depth)
    (Nat.cast_nonneg (α := ℚ) (n^96))
  rw [add_mul] at c
  have nn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ nn
  rw [one_mul,mul_assoc,← Nat.cast_mul,← pow_succ]
  exact c.trans ((add_le_add a diff).trans (by norm_num;exact_mod_cast hn))

end Spanning.Random
