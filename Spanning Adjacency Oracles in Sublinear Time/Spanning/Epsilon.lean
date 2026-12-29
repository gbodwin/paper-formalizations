import Spanning.Adaptive
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log

namespace Spanning.State
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {V : Type} [DecidableEq V] [Fintype V] {ε : K} {L n : ℕ}

def allowance (ε : K) (n L : ℕ) := ⌊ε*n/L⌋₊
def factor (ε : K) (L : ℕ) := ⌈(L : K)/ε⌉₊

theorem allowance_le (ep : 0 < ε) (n L : ℕ) :
    (allowance ε n L : K) ≤ ε*n/L :=
  Nat.floor_le (div_nonneg (mul_nonneg ep.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem total_extra (ep : 0 < ε) (lp : 0 < L) (n : ℕ) :
    ((L * allowance ε n L : ℕ) : K) ≤ ε*n := by
  rw [Nat.cast_mul,mul_comm]
  exact (le_div_iff₀ (by exact_mod_cast lp : 0 < (L : K))).mp (allowance_le ep n L)

omit [DecidableEq V] in
theorem rounded (ep : 0 < ε) (es : ε < 1) (lp : 0 < L) (large : Fintype.card V ≤ 2^L) :
    Parameters V L (allowance ε (Fintype.card V) L) (factor ε L) := by
  let n := Fintype.card V
  have hl : 0 < (L : K) := by exact_mod_cast lp
  have a : (L : K) / ε ≤ factor ε L := Nat.le_ceil _
  have hp := lt_of_lt_of_le (div_pos hl ep) a
  refine ⟨large,?_,by exact_mod_cast hp,?_⟩
  · have h := (total_extra ep lp n).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) es.le)
    exact_mod_cast h
  · have u : ε*n/L < (allowance ε n L : K) + 1 := Nat.lt_floor_add_one _
    have u' := (div_lt_iff₀ hl).mp u
    have b := (div_le_iff₀ ep).mp a
    have g := mul_le_mul_of_nonneg_left b
      (show 0 ≤ (allowance ε n L : K)+1 from add_nonneg (Nat.cast_nonneg _) zero_le_one)
    have h : (n : K) ≤ (factor ε L : K) * ((allowance ε n L : K)+1) := by
      apply le_of_mul_le_mul_left _ ep
      exact (u'.le.trans g).trans (le_of_eq (by ring))
    exact_mod_cast h

theorem dyadic_budget (hn : 2 ≤ n) (hl : L ≤ n) (large : n ≤ 2^L) :
    (n+L)*n^97 ≤ 2^(L*99) := by
  have h : n+L ≤ n^2 := by
    calc
      n+L ≤ n*2 := by omega
      _ ≤ n*n := Nat.mul_le_mul_left _ hn
      _ = _ := (pow_two _).symm
  calc
    _ ≤ n^2 * n^97 := Nat.mul_le_mul_right _ h
    _ = n^99 := (pow_add n 2 97).symm
    _ ≤ (2^L)^99 := Nat.pow_le_pow_left large _
    _ = _ := (pow_mul _ _ _).symm

def success (G : Graph V) (ε : K) (L : ℕ) (z : RunState V) :=
  z.b = L ∧ (∀ b < L, ((successes G (z.exit b) b).card : K) ≤ ε * Fintype.card V / L) ∧
  Spans G (output G z.cur) ∧ ((output G z.cur).card : K) ≤ (1+ε)*Fintype.card V

open Classical in
/-- Lemmas 2.3 and 2.5 together for the ideal uniform sampler. The bound is
on the probability of *any* exit violating the allowance, or failure of either
output guarantee. In particular it holds for arbitrarily small positive ε. -/
theorem ideal_guarantee (G : Graph V) (hn : 2 ≤ Fintype.card V)
    (ep : 0 < ε) (es : ε < 1) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    Dice.prob (fun z => ¬success G ε L z)
      (process G L (factor ε L) (L*99) (n+L) initial) * ((n^97 : ℕ) : ℚ) ≤ 1 := by
  intro n L
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have p := rounded ep es lp (V := V) large
  let P := fun z => ¬success G ε L z
  let D := process G L (factor ε L) (L*99) (n+L) initial
  have bound : Dice.prob P D * ((2^(L*99) : ℕ) : ℚ) ≤ ((n+L : ℕ) : ℚ) := by
    apply adaptive p (L*99) _ _ (valid_initial G L _)
    intro u v eq no
    apply no
    have past : Past G u.2.cur L (allowance ε n L) u.2.exit := by
      have h := v.past
      rw [eq] at h
      exact h
    refine ⟨eq,fun i hi => le_trans (Nat.cast_le.mpr (past i hi).2)
      (allowance_le ep n L),lemma_2_4 v.built,?_⟩
    have c := size_at_exits v.built large u.2.exit (fun i hi => (past i hi).1)
      (fun i hi => (past i hi).2)
    have le : (output G u.2.cur).card ≤ n + L * allowance ε n L :=
      c.trans (Nat.add_le_add_right (Nat.sub_le n 1) _)
    apply le_trans (Nat.cast_le.mpr le)
    rw [Nat.cast_add,add_mul,one_mul]
    exact add_le_add_right (total_extra ep lp n) _
  have a : (0 : ℚ) < ((n+L : ℕ) : ℚ) := by exact_mod_cast (show 0 < n+L by omega)
  have b : ((n+L : ℕ) : ℚ) * ((n^97 : ℕ) : ℚ) ≤ ((2^(L*99) : ℕ) : ℚ) := by
    exact_mod_cast dyadic_budget hn hl large
  apply le_of_mul_le_mul_right _ a
  rw [one_mul,mul_assoc,mul_comm _ ((n+L : ℕ) : ℚ)]
  exact (mul_le_mul_of_nonneg_left b (Dice.prob_unit P D).1).trans bound

end Spanning.State
