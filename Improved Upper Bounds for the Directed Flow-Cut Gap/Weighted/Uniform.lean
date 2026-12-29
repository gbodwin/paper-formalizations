import Weighted.Plan
namespace Directed.Weighted
open Finset Maker
variable {V K : Type} [Fintype V] [LinearOrder V]
 [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
 {k s : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G]

theorem cost_cast {m d z : ℕ} (dp : 0 < d) (hk : 0 < k) (l : 1/k ≤ d)
    (hs : 1 ≤ s) (hz : (m:K)*k ≤ s^2) (p : 0 ≤ Source.factor m)
    (b : Source.factor m ≤ A) (h : (z:ℝ)^2 ≤ ((m:ℝ)/d)^3 * Source.factor m ^ 2) :
    (z:K) ≤ m*k*(A*s) := by
  have e : (z:ℝ)^2*d^3 ≤ (m:ℝ)^3*A^2 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<d^3)).mp
    rw [mul_div_right_comm,← div_pow]
    exact h.trans (by gcongr)
  have e' : (z:K)^2*d^3 ≤ (m:K)^3*A^2 := by
    exact_mod_cast (show z^2*d^3 ≤ m^3*A^2 by exact_mod_cast e)
  have v : (1:K) ≤ d*k := (div_le_iff₀ hk).mp l
  have sp : 0 < s := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (z:K)^2*(d*k)^3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ v)
    _ = (z:K)^2*d^3*k^3 := by ring
    _ ≤ (m:K)^3*A^2*k^3 := by gcongr
    _ = (m*k)*((m:K)^2*A^2*k^2) := by ring
    _ ≤ s^2*((m:K)^2*A^2*k^2) := by gcongr
    _ = _ := by ring

theorem uniform_spec (C : ℕ) (cap : Cap N A) (hn : 1 ≤ n)
    (lo : n ≤ Fintype.card V) (up : Fintype.card V ≤ N)
    (hk : 0 < k) (one : 1 ≤ (Fintype.card V:K)*k)
    (hs : 1 ≤ s) (hz : (Fintype.card V:K)*k ≤ s^2) :
    Good C n N (uniform G k C) (Cuts G (fun _ => k))
      (fun Y => (Y.card:K) ≤ Fintype.card V*k*(A*s)) := by
  let m := Fintype.card V
  let d := ⌈1/k⌉₊
  have dp : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have du : d ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hk).mpr one)
  have ok := fun {Y : Finset V} => uniform_cut G hk (d:=d) (Y:=Y) (fun _ h => Nat.ceil_le.mpr h)
  unfold uniform
  split
  next h =>
    have lp : 1 ≤ (d:ℝ) := by exact_mod_cast dp
    have mp : (d:ℝ) ≤ Fintype.card V := by exact_mod_cast du
    obtain ⟨a,b,_⟩ := Ram.certified G (by omega) lp mp (Source.admits h) C
    obtain ⟨_,r⟩ := Source.lemma9 G h lp mp C
    rw [Nat.ceil_natCast] at b r
    have q : 0 ≤ Source.factor m := by
      have z := log_pos (show 2 ≤ m by unfold m; omega)
      unfold Source.factor Adaptive.overhead Adaptive.extra Adaptive.bank
      positivity
    refine ⟨up,by simpa [Plan.bits,show Fintype.card V ≠ 0 by omega] using a,?_,
      fun t => ok (b t).2.1,?_⟩
    · intro t ht
      exact (b t).2.2 (by simpa [Plan.bits,show Fintype.card V ≠ 0 by omega] using ht)
    simp only [Plan.bits,show Fintype.card V ≠ 0 by omega,↓reduceIte]
    apply le_trans _ (r.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<(n:ℝ)^C)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr lo) C)))
    apply Fair.Code.monotone
    intro t _
    split
    · split <;> norm_num
    next bad =>
      split
      · norm_num
      next small => exact False.elim (bad (cost_cast dp hk (Nat.le_ceil _) hs hz q
        (cap.2 _ up) (le_of_not_gt small)))
  next h =>
    apply Good.pure
    · exact ok (Difference.all_ok G (by positivity))
    rw [card_univ]
    have ha : (2:K) ≤ A := by exact_mod_cast cap.1
    have y : (Fintype.card V:K) ≤ 2 := by exact_mod_cast (by omega : Fintype.card V ≤ 2)
    exact (y.trans ha).trans ((le_mul_of_one_le_right (by positivity) hs).trans
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (by linarith)) one))
end Directed.Weighted
