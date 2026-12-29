import Spanning.MeterEnd
import Spanning.StreamingOracle
import Spanning.Charged

namespace Spanning.Memory.Meter
open Sampling Sampling.Machine Random State RAM Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K]

def success (I : Input n) (ε : K) (nVisits : ℕ) (y : Option (Result n) × ℕ) :=
  Matches I ε y.1 ∧ y.2 ≤ nVisits ∧ ∀ x, y.1 = some x → Readable x.code

theorem visits_ok (hn : 2 ≤ n) (lp : 0 < Nat.clog 2 n)
    (a : Port.Tape n (Nat.clog 2 n) R) (I : Input n) (ε : K) (D B : ℕ)
    (h : ¬Random.error I ε D (changesBound n (Nat.clog 2 n)) B
      ((Port.protocol hn (Nat.clog 2 n) R a).run I).1) :
    success I ε (2*envelope n (Nat.clog 2 n) R) (counted hn (Nat.clog 2 n) R a I) := by
  have eq := counted_eq hn _ _ a I
  rw [fast_eq] at eq
  refine ⟨eq.symm ▸ matches_of_good I ε _ _ _ _ h,?_,fun x ok =>
    decoder_safe hn R a I (eq.symm.trans ok)⟩
  cases e : ((Port.protocol hn (Nat.clog 2 n) R a).run I).1 with
  | none => rw [e] at h; exact False.elim (h trivial)
  | some x =>
    rw [e,Random.error] at h
    exact visit_cap hn lp a I (eq.trans e) (not_not.mp h).2.2.1

variable [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

open Classical in
theorem joint_count (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let M := 2*envelope n L R
    (M : K) ≤ 256000*n*(L:K)^4/ε ∧
    ∀ I : Input n,
      (∀ a, ((charged hn L R a I).2 : K) ≤ 163840000*n*(L:K)^6/ε ∧
        ((fast hn L R a).run I).2 ≤ Port.depth n L R+n) ∧
      (univ.filter fun a => ¬success I ε M (counted hn L R a I)).card * n^95 ≤
        Fintype.card (Port.Tape n L R) := by
  intro L R M
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  constructor
  · have ⟨p,s⟩ := resolution_range hn ep es
    have bound : (envelope n L R : K) ≤ 128000*n*(L:K)^4/ε :=
      (envelope_field hn p s).trans
        (div_le_div_of_nonneg_left (by positivity) ep (le_max_left ..))
    unfold M
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0:K) ≤ 2)).trans (le_of_eq (by ring))
  intro I
  constructor
  · intro a
    rw [fast_eq]
    exact ⟨charge_field hn ep es a I,Port.probe_bound ..⟩
  have h := ((Port.probe_oracle hn ep es).2.2.2 I).2
  apply fraction _ _ _ h
  intro a
  let D := drawsBound n L R (L*99)
  let U := changesBound n L
  let B := (n+L)*(height n+1)
  let y := ((Port.protocol hn L R a).run I).1
  change (if ¬success I ε M (counted hn L R a I) then (1:ℚ) else 0) ≤ loss I ε D U B y
  rw [← indicator]
  dsimp only
  by_cases bad : Random.error I ε D U B y
  · rw [ite_eq_left bad]
    split <;> norm_num
  · have s : success I ε M (counted hn L R a I) := visits_ok hn lp a I ε D B bad
    rw [ite_eq_right bad,ite_eq_right (not_not.mpr s)]

end Spanning.Memory.Meter
