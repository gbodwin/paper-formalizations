import Transfer.Intervals
namespace PolynomialVFT.Range52

/-- A prime strictly between successive powers beyond a fixed index. -/
def Consecutive (m R : ℕ) : Prop :=
  ∀ t : ℕ, R ≤ t → ∃ p : ℕ, Nat.Prime p ∧ t^m < p ∧ p < (t+1)^m

/-- Two steps in the base account for rounding down and then moving to
the preceding complete interval. -/
theorem loss (m t : ℕ) :
    (t+2)*(t+2)^m ≤ (t+2)*t^m + 2*m*(t+2)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.mul_le_mul_left t ih
    have hk := Nat.mul_le_mul_right (2*m*(t+2)^m) (show t ≤ t+2 by omega)
    rw [pow_succ,pow_succ]
    nlinarith only [h,hk]

theorem interpolate {m t F : ℕ} (hf : 1 ≤ F) (ht : 2*m*F ≤ t+2) :
    (t+2)^m*(F-1) ≤ t^m*F := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t+2 by omega)
  have h := Nat.mul_le_mul_right F (loss m t)
  have hh := Nat.mul_le_mul_right ((t+2)^m) ht
  have hx := congrArg (fun z => (t+2)*(t+2)^m*z) (Nat.sub_add_cancel hf)
  nlinarith only [h,hh,hx]

theorem preceding {m R q D : ℕ} (hm : 1 ≤ m) (h : Consecutive m R)
    (hR : (R+2)^m ≤ 2*q) (hs : (2*m*max 4 D)^m ≤ 2*q) :
    ∃ p : ℕ, Nat.Prime p ∧ 3*q ≤ 2*p ∧ p < 2*q ∧ (2*q-p)*D ≤ 2*q := by
  have hw : ∃ z : ℕ, 2*q < z^m :=
    ⟨2*q+1, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by omega) _)⟩
  let z := Nat.find hw
  have hz : 2*q < z^m := Nat.find_spec hw
  have hu : R+2 < z := by
    by_contra! hc
    exact hz.not_ge ((Nat.pow_le_pow_left hc m).trans hR)
  have hv : 2*m*max 4 D < z := by
    by_contra! hc
    exact hz.not_ge ((Nat.pow_le_pow_left hc m).trans hs)
  let t := z-2
  have ht : z = t+2 := by unfold t;omega
  have hl : (t+1)^m ≤ 2*q :=
    le_of_not_gt (Nat.find_min hw (show t+1 < z by omega))
  obtain ⟨p,hp,h1,h2⟩ := h t (by omega)
  have h3 := h2.trans_le hl
  let F := max 4 D
  have hb : 2*q*(F-1) ≤ p*F := by
    apply le_trans (Nat.mul_le_mul_right _ hz.le)
    rw [ht]
    exact (interpolate (by unfold F;omega) (by unfold F;omega)).trans
      (Nat.mul_le_mul_right _ h1.le)
  have hgap : (2*q-p)*F ≤ 2*q := by
    rw [Nat.sub_mul]
    rw [Nat.mul_sub,mul_one] at hb
    omega
  have h4 := (Nat.mul_le_mul_left (2*q-p) (le_max_left 4 D)).trans hgap
  exact ⟨p,hp,by omega,h3,(Nat.mul_le_mul_left _ (le_max_right 4 D)).trans hgap⟩

end PolynomialVFT.Range52
