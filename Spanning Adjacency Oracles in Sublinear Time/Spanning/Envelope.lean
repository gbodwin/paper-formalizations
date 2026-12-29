import Spanning.Rate
import Spanning.ScaleCost
import Spanning.Vacant

namespace Spanning.Sampling.Machine
open State

/-! Resource envelope. Count batch headers, positions in sampled tapes,
visits for maintenance, and per trial at most two scans of the headers
and five index selections (ticket, slot, threshold, neighbor, coin).
This is a visit and randomness bound, not a bit complexity claim. -/

def envelope (n L R : ℕ) :=
  (n+L)*L + drawsBound n L R (L*99) + changesBound n L +
    verticesTried n L R * (2*L+5)

theorem envelope_nat {n R : ℕ} (hn : 2 ≤ n) (rp : 1 ≤ R) :
    let L := Nat.clog 2 n
    envelope n L R ≤ 64000*n*L^3*R := by
  intro L
  have lp : 1 ≤ L := Nat.clog_pos (by decide) hn
  have hl : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self).le
  have a := tried_le (show 1 ≤ n by omega) lp rp
  have b : drawsBound n L R (L*99) ≤ verticesTried n L R := by
    unfold verticesTried
    omega
  have c : verticesTried n L R * (2*L+6) ≤ 63360*n*L^3*R :=
    (Nat.mul_le_mul a (show 2*L+6 ≤ 8*L by omega)).trans (le_of_eq (by ring))
  have d : (n+L)*L ≤ 2*n*L := Nat.mul_le_mul_right _ (by omega)
  have e : n*L ≤ n*L^3*R :=
    calc
      n*L ≤ n*L^3 := Nat.mul_le_mul_left n (by simpa using Nat.pow_le_pow_right lp (show 1 ≤ 3 by decide))
      _ ≤ _ := Nat.le_mul_of_pos_right _ rp
  have f : changesBound n L ≤ 18*n*L := updates_le hn
  unfold envelope
  calc
    _ ≤ (2*n*L + verticesTried n L R + 18*n*L) +
          verticesTried n L R * (2*L+5) := by omega
    _ = 20*(n*L) + verticesTried n L R * (2*L+6) := by ring
    _ ≤ 20*(n*L^3*R) + 63360*n*L^3*R := Nat.add_le_add (Nat.mul_le_mul_left _ e) c
    _ = 63380*n*L^3*R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {ε : K} {n : ℕ}

theorem envelope_field (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    (envelope n L (factor ε L) : K) ≤ 128000*n*(L:K)^4/ε := by
  intro L
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have rp : 0 < factor ε L := Nat.ceil_pos.mpr (div_pos (by exact_mod_cast lp) ep)
  rw [le_div_iff₀ ep]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (envelope_nat hn rp)) ep.le)
  rw [Nat.cast_mul,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (factor_bound ep es lp) (Nat.cast_nonneg _))
  push_cast
  unfold L
  exact le_of_eq (by ring)

open Classical in
/-- Joint failure, capped trials, draw and update budgets, and the
arithmetic resource envelope. All parameters are independent of the
degree distribution and adjacency list order. -/
theorem bounded_oracle (I : Input n) (o : Order n) (hn : 2 ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor ε L
    let j := L*99
    let D := drawsBound n L R j
    let U := changesBound n L
    let T := verticesTried n L R
    (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε ∧
    timed I o L R j (Nat.le_pow_clog (by decide) n) (fun x => ¬goodOutput I ε D U x)
      (n+L) initial (init I o) (initial_ok I o) 0 (2*n) T *
        ((n^96 : ℕ) : ℚ) ≤ 1 := by
  intro L R j D U T
  refine ⟨envelope_field hn ep es,?_⟩
  have pos : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ pos
  rw [one_mul,mul_assoc,← Nat.cast_mul (n^96) n,← pow_succ]
  exact (timed_guarantee I o hn ep es).trans (by exact_mod_cast hn)

end Spanning.Sampling.Machine
