import OnlineReachabilityPreservers.ZTwinMaximum
import OnlineReachabilityPreservers.JointTrim

/-! Shrinking both budgets by at most two costs at most a factor
two in the score. The two rounding ratios can be different. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Finset
variable {n p k N P v q : ℕ} {half : Bool} {s : ℝ}

theorem scale (vn : v ≤ n) (qp : q ≤ p) (nv : n ≤ 2*v) (pq : p ≤ 2*q) :
    (n:ℝ)*p*weight v q ≤ 2*v*q*weight n p := by
  have side (a b x y : ℕ) (h : b ≤ 2*y) (l : y ≤ b) :
      (a:ℝ)*b*(x*root y) ≤ 2*x*y*(a*root b) := by
    calc
      _ ≤ (a:ℝ)*(2*y)*(x*root b) := by
        unfold root
        have g : (b:ℝ) ≤ 2*y := by exact_mod_cast h
        gcongr
      _ = _ := by ring
  unfold weight
  linarith only [side n p v q pq qp,side p n q v nv vn]

theorem Bound.double (b : Bound half k N P s) (hs : 0 ≤ s) :
    Bound half k (2*N) (2*P) (2*s) := by
  intro n hn p hp pn pp paths ss ok
  let v := min n N
  let q := min p P
  have vn : v ≤ n := min_le_left _ _
  have qp : q ≤ p := min_le_left _ _
  have nv : n ≤ 2*v := by unfold v; omega
  have pq : p ≤ 2*q := by unfold q; omega
  let S := pieceIncidences paths univ
  obtain ⟨T,ts,vt,ht⟩ := Joint.trim S Prod.snd vn (u:=v)
    (by rw [mul_comm n]; exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image Prod.snd)))
  obtain ⟨U,ut,qu,hu⟩ := Joint.trim T Prod.fst qp (u:=q)
    (by rw [mul_comm p]; exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (T.image Prod.fst)))
  have vu := (card_le_card (image_mono (f:=Prod.snd) ut)).trans vt
  have top : (U.card:ℝ) ≤ s*weight v q := by
    by_cases h : U.Nonempty
    · obtain ⟨rows,sim,legal,total⟩ := power_restrict_incidences paths ss ok U (ut.trans ts)
      rw [← total]
      exact (b _ (vu.trans (min_le_right _ _)) _ (qu.trans (min_le_right _ _))
        (card_pos.mpr (h.image _)) (card_pos.mpr (h.image _)) rows sim legal).trans
        (mul_le_mul_of_nonneg_left (mono vu qu) hs)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    unfold weight root
    positivity
  have pos : (0:ℝ) < v*q := by
    have : 0 < v := by omega
    have : 0 < q := by omega
    positivity
  rw [← pieceIncidences_card ss univ]
  apply le_of_mul_le_mul_left _ pos
  have x : (v:ℝ)*S.card ≤ (n:ℝ)*T.card := by exact_mod_cast ht
  have y : (q:ℝ)*T.card ≤ (p:ℝ)*U.card := by exact_mod_cast hu
  change (v:ℝ)*q*S.card ≤ _
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left top (show (0:ℝ) ≤ n*p by positivity),
    mul_le_mul_of_nonneg_left (scale vn qp nv pq) hs]

end OnlineReachabilityPreservers.Twin
