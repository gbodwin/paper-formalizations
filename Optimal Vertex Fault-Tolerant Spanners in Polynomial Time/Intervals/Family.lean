import Intervals.Generated

noncomputable section
namespace PolynomialVFT.Interval
open Range52
variable {V : Type} [Fintype V] {q p d D A B : ℕ}

/-- Exact whenever a given degree fits the volume and collision budgets. -/
theorem criterion (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q)
    (hn : q ≤ Fintype.card V) (hD : D = Nat.clog q (Fintype.card V))
    (ha : B*D ≤ A)
    (hc : 2^71 < q → q < Fintype.card V →
      let p := (probe (2*q)).1
      ∃ d, 1 ≤ d ∧ d ≤ D ∧ Fintype.card V ≤ p^d*(p/2) ∧ B*(q*(2*d)) ≤ A*p) :
    Family rank q A B (568*q) := by
  by_cases hs : q ≤ 2^71
  · exact small rank hq hn hs (hD ▸ ha)
  rcases hn.eq_or_lt with he|he
  · have : NeZero q := ⟨by omega⟩
    exact supply (simple_case rank hn (Or.inl he.ge)) ha (by omega)
  obtain ⟨d,hd,hl,hv,hg⟩ := hc (by omega) he
  exact large rank (by omega) he hd rfl hv
    (hl.trans (hD.le.trans (depth_bound hq))) hg

theorem standard_volume (hq : 2^71 < q) (hn : q < Fintype.card V)
    (hD : D = Nat.clog q (Fintype.card V)) (hp : p = (probe (2*q)).1) :
    1 ≤ D-1 ∧ Fintype.card V ≤ p^(D-1)*(p/2) ∧ 12*q < 7*p := by
  have hq' : 1 < q := by omega
  have hd : 1 < D := by rw [hD,Nat.lt_clog_iff_pow_lt hq',pow_one]; exact hn
  have hl := (choose_prime hq.le).2.1
  rw [← hp] at hl
  refine ⟨by omega,?_,hl⟩
  have ht : Fintype.card V ≤ q^D := by rw [hD]; exact Nat.le_pow_clog hq' _
  exact ht.trans (by
    have h := room (D-1) (p:=p) (s:=p/2) (q:=q) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h)

/-- The exact printed collision factor for all alphabet sizes with D ≤ 7,
and also for every q ≤ 2^71, with no upper bound on D in that branch. -/
theorem seven (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q)
    (hn : q ≤ Fintype.card V) (hD : D = Nat.clog q (Fintype.card V))
    (hr : D ≤ 7 ∨ q ≤ 2^71) : Family rank q D 1 (568*q) := by
  apply criterion rank hq hn hD (by simp)
  intro hs he
  let p := (probe (2*q)).1
  obtain ⟨hd,hv,hl⟩ := standard_volume hs he hD (p:=p) rfl
  refine ⟨D-1,hd,by omega,hv,?_⟩
  have hh : 7*(D-1) ≤ 6*D := by omega
  nlinarith only [Nat.mul_le_mul_left q hh,Nat.mul_le_mul_right D hl.le]

/-- All sizes, allowing a larger factor only after D = 7. -/
theorem general (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q)
    (hn : q ≤ Fintype.card V) (hD : D = Nat.clog q (Fintype.card V)) :
    Family rank q (max (6*D) (7*(D-1))) 6 (568*q) := by
  apply criterion rank hq hn hD (le_max_left _ _)
  intro hs he
  let p := (probe (2*q)).1
  obtain ⟨hd,hv,hl⟩ := standard_volume hs he hD (p:=p) rfl
  refine ⟨D-1,hd,by omega,hv,?_⟩
  exact le_trans (by nlinarith only [Nat.mul_le_mul_right (D-1) hl.le])
    (Nat.mul_le_mul_right p (le_max_right (6*D) (7*(D-1))))

theorem extra_volume (hq : 2^71 < q) (hl : 12*q < 7*p) (hd : 3 ≤ d) :
    2*q^(d+1) ≤ p^d*(p/2) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h : 3*q ≤ 2*p := by omega
    have hs : 2*q ≤ 3*(p/2) := by omega
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left h 3) hs
    ring_nf at hh ⊢
    omega
  | succ d _ ih =>
    rw [pow_succ q,pow_succ p,← mul_assoc,mul_right_comm (p^d)]
    exact Nat.mul_le_mul ih (by omega)

/-- Beyond seven chunks, an extra part of the next seven ranges still fits. -/
theorem fringe (rank : V ≃ Fin (Fintype.card V)) (hq : 2 ≤ q)
    (hn : q ≤ Fintype.card V) (hD : D = Nat.clog q (Fintype.card V))
    (hr : D ≤ 14) (hs : Fintype.card V ≤ 2*q^(D-1)) :
    Family rank q D 1 (568*q) := by
  by_cases ht : D ≤ 7
  · exact seven rank hq hn hD (Or.inl ht)
  apply criterion rank hq hn hD (by simp)
  intro hu _
  let p := (probe (2*q)).1
  have hl : 12*q < 7*p := (choose_prime hu.le).2.1
  refine ⟨D-2,by omega,by omega,?_,?_⟩
  · have hv := extra_volume hu hl (show 3 ≤ D-2 by omega)
    rw [show D-2+1=D-1 by omega] at hv
    exact hs.trans hv
  · have hh : 7*(D-2) ≤ 6*D := by omega
    nlinarith only [Nat.mul_le_mul_left q hh,Nat.mul_le_mul_right D hl.le]

end PolynomialVFT.Interval
