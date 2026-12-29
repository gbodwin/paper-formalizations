import Spanning.JointFive
import Spanning.Sparse
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

/-! A rounded implementation for positive real parameters. The comparison
to the low-degree cutoff is performed before rounding. -/
namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

structure Parameters (G : Graph (Vertex n)) (D C r : K) : Prop where
  cp : 1 ≤ C
  dp : 0 < D
  rp : 1 ≤ r
  bound : r ≤ C*D
  lower : ∀ v, D ≤ C*(deg G v : K)
  upper : ∀ v, (deg G v : K) ≤ C*D

variable (p : Parameters G D C r)
include p

theorem margins :
    0 < ⌈C⌉₊ ∧ 0 < ⌈D⌉₊ ∧ 0 < ⌈r⌉₊ ∧ ⌈r⌉₊ ≤ ⌈C⌉₊*⌈D⌉₊ ∧
    (∀ v, ⌈D⌉₊ ≤ ⌈C⌉₊*deg G v) ∧ (∀ v, deg G v ≤ ⌈C⌉₊*⌈D⌉₊) := by
  have a := mul_le_mul (Nat.le_ceil C) (Nat.le_ceil D) p.dp.le (Nat.cast_nonneg _)
  refine ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le p.cp), Nat.ceil_pos.mpr p.dp,
    Nat.ceil_pos.mpr (zero_lt_one.trans_le p.rp),Nat.ceil_le.mpr ?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact p.bound.trans a
  · intro v
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact (p.lower v).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  · intro v
    exact_mod_cast (p.upper v).trans a

theorem assigned (hn : 2 ≤ n) :
    let d := ⌈D⌉₊
    let c := ⌈C⌉₊
    let E := words (Vertex n) (range d)
    E.Nonempty ∧ n^22 * (unclustered G univ d (100*c*Nat.clog 2 n)).card ≤ E.card := by
  intro d c E
  obtain ⟨_,dp,_,_,lo,_⟩ := margins p
  have t := claim_4_1 G d c (by rw [Fintype.card_fin]; exact hn) (fun v =>
    (lo v).trans (Nat.mul_le_mul_left _ (deg_le G v)))
  simp only [Fintype.card_fin] at t
  refine ⟨Fintype.piFinset_nonempty.mpr fun _ => ⟨0,mem_range.mpr dp⟩,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [← Nat.mul_assoc,Nat.mul_comm n]
  have le := (Nat.mul_le_mul_left (n^22) (show n ≤ n+1+n^2 by omega)).trans (failure_factor hn)
  exact (Nat.mul_le_mul_right _ le).trans t

omit [FloorSemiring K] in
theorem sparse_input : (G.card : K) ≤ n*(C*D) := by
  have a : G.card ≤ ∑ v, deg G v := Scan.edges_le G
  apply (Nat.cast_le.mpr a).trans
  rw [Nat.cast_sum]
  have t := sum_le_sum (s := univ) fun v _ => p.upper v
  simpa using t

end Spanning.Regular
