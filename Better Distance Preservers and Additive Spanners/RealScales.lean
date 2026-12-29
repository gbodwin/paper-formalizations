import RealCover

namespace Better.Balls
open Finset Real
universe u

theorem round_scales {β E : ℝ} (hβ : 1 ≤ β) (he : 1 ≤ E) :
    ∃ b e : ℕ, 0 < b ∧ 0 < e ∧ β ≤ (b:ℝ)^3 ∧ (b:ℝ)^3 ≤ 8*β ∧
      E ≤ (e:ℝ) ∧ (e:ℝ) ≤ 2*E := by
  let b := ⌈β^(1/3:ℝ)⌉₊
  let e := ⌈E⌉₊
  have bp : 0 < β := by linarith
  have root : 1 ≤ β^(1/3:ℝ) := one_le_rpow hβ (by norm_num)
  have lo : β^(1/3:ℝ) ≤ b := Nat.le_ceil _
  have hi : (b:ℝ) ≤ 2*β^(1/3:ℝ) := by
    unfold b;linarith [Nat.ceil_lt_add_one (show 0 ≤ β^(1/3:ℝ) by positivity)]
  have le : E ≤ e := Nat.le_ceil _
  refine ⟨b,e,by exact_mod_cast (root.trans lo),by exact_mod_cast (he.trans le),?_,?_,le,?_⟩
  · simpa only [third bp.le] using pow_le_pow_left₀ (by positivity) lo 3
  · simpa only [mul_pow,third bp.le,show (2:ℝ)^3=8 by norm_num] using
      pow_le_pow_left₀ (by positivity) hi 3
  unfold e
  linarith [Nat.ceil_lt_add_one (show 0 ≤ E by linarith)]

theorem threshold_real {ε β : ℝ} {n D a b : ℕ}
    (ha : 0 < a) (sl : 1 ≤ ε*a) (small : D^a ≤ n) (hd : 2 ≤ D)
    (hβ : 1 ≤ β) (hi : (b:ℝ)^3 ≤ 8*β) :
    allowance b D (internalFactor D) ≤ ⌊β*(n:ℝ)^(29*ε)⌋₊ := by
  have hn : 0 < n := (pow_pos (by omega : 0 < D) a).trans_le small
  apply (threshold_room ha sl small hd).trans
  apply Nat.floor_mono
  have two : (2:ℝ) ≤ (n:ℝ)^ε :=
    (show (2:ℝ) ≤ D by exact_mod_cast hd).trans (power_dilation ha hn sl small)
  have eight := pow_le_pow_left₀ (by norm_num) two 3
  rw [show 29*ε=ε*↑(3:ℕ)+26*ε by push_cast;ring, rpow_add (by positivity : 0 < (n:ℝ)),
    rpow_mul_natCast (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hi.trans (by nlinarith)) (by positivity)

theorem quota_real {β E : ℝ} {b e : ℕ} (hβ : 1 ≤ β) (he : 1 ≤ E)
    (lb : β ≤ (b:ℝ)^3) (le : E ≤ (e:ℝ)) :
    β^(5/3:ℝ)*E ≤ ((b^3*(b^2*e):ℕ):ℝ) := by
  have bp : 0 ≤ β := by linarith
  have scale := rpow_le_rpow bp lb (show (0:ℝ) ≤ 5/3 by norm_num)
  rw [← rpow_natCast_mul (by positivity)] at scale
  norm_num at scale
  push_cast
  exact (mul_le_mul scale le (by linarith) (by positivity)).trans (le_of_eq (by ring))

theorem real_sixteen {V : Type u} [Fintype V] {b a D K e : ℕ} {E : ℝ}
    (conj : Conjecture.{u} K) (G : SimpleGraph V) (ha : 0 < a) (he : 1 ≤ E)
    (le : E ≤ (e:ℝ)) (up : (e:ℝ) ≤ 2*E)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) :
    ∃ (H : SimpleGraph V)
      (I : Initial G H a b D e (2*K+internalK a) (internalFactor D) (b*e) (b^2*e)),
      ClassifiedReal E I (LargeAt E) := by
  have ep : 0 < e := by exact_mod_cast (he.trans le)
  have inner : AtVolume.{u} (Fintype.card V) (2*K+internalK a) (internalFactor D)
      (b*e) e b (b^2*e) := by
    intro W inst L sz vol
    obtain ⟨J,d,span,cost,err⟩ := internal_proved ha ep dil L sz
    exact ⟨J,d,span,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))),
      scale_error (by ring_nf;exact le_rfl) vol err⟩
  have choice (v : V) (r : ℕ) (_ : b^3 ≤ r) (_ : r ≤ 2*(b^3*D))
      (small : ¬ LargeAt E r (ball G v (2*r)).card) :
      GuardReal E G v r e (2*K+internalK a) := by
    obtain ⟨s,lo,hi,thin⟩ := (real_fourteen G v r (by linarith : 0 ≤ E)).resolve_left small
    refine ⟨s,lo,hi,thin,printed_boundary conj ep v ?_⟩
    have bound := LE.le.trans thin (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) le 3) (Nat.cast_nonneg _))
    exact_mod_cast bound
  obtain ⟨H,I,h⟩ := cover_real G le_rfl ha dil inner (LargeAt E)
      (fun _ _ lo large => real_volume lo large up) choice
  exact ⟨H,I,h⟩
end Better.Balls
