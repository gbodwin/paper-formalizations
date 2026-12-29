import ShortcutComm.Plant
import ShortcutComm.Transcript

/-! Cut and paste. The selector makes the two inputs independent, even
after the special coordinate has been overwritten. Swapping Bob's portions
of two samples is a bijection, giving the rank-one count identity. -/

namespace ShortcutComm.Info
noncomputable section
open Finset

variable {I : Type} {r : ℕ} {f : Cube I → Cube I → Label r}

def exchange (z : Cube I) : Cube I × Cube I ≃ Cube I × Cube I where
  toFun p := (fun j => if z j then p.2 j else p.1 j,
    fun j => if z j then p.1 j else p.2 j)
  invFun p := (fun j => if z j then p.2 j else p.1 j,
    fun j => if z j then p.1 j else p.2 j)
  left_inv p := by ext j <;> cases h : z j <;> simp [h]
  right_inv p := by ext j <;> cases h : z j <;> simp [h]

theorem Rect.switch (hf : Rect f) (a b u v : Cube I) (t : Label r) :
    f a b = t ∧ f u v = t ↔ f a v = t ∧ f u b = t := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(hf a b u v (h.trans k.symm)).trans k,(hf u v a b (k.trans h.symm)).trans h⟩
  · rintro ⟨h,k⟩
    exact ⟨(hf a v u b (h.trans k.symm)).trans k,(hf u b a v (k.trans h.symm)).trans h⟩

theorem Rect.product (hf : Rect f) (a b u v : Cube I) (t : Label r) :
    indicator (f a b) t * indicator (f u v) t =
      indicator (f a v) t * indicator (f u b) t := by
  have hm (p q : Label r) :
      indicator p t * indicator q t = if p = t ∧ q = t then 1 else 0 := by
    by_cases h : p = t <;> by_cases k : q = t <;> simp [indicator,h,k]
  simp only [hm,hf.switch a b u v t]

variable [DecidableEq I]

theorem swap_first (f : Cube I → Cube I → Label r) (z w u : Cube I) (i : I) (a b : Bool) :
    plant f z i a b (exchange z (w,u)).1 = f (X z w i a) (Y z u i b) := by
  unfold plant
  congr 1
  · funext j; cases h : z j <;> simp [X,left,exchange,h]
  · funext j; cases h : z j <;> simp [Y,right,exchange,h]

theorem swap_second (f : Cube I → Cube I → Label r) (z w u : Cube I) (i : I) (a b : Bool) :
    plant f z i a b (exchange z (w,u)).2 = f (X z u i a) (Y z w i b) := by
  unfold plant
  congr 1
  · funext j; cases h : z j <;> simp [X,left,exchange,h]
  · funext j; cases h : z j <;> simp [Y,right,exchange,h]

variable [Fintype I]

theorem paired (f : Cube I → Cube I → Label r) (z : Cube I) (i : I) (t : Label r)
    (a b c d : Bool) :
    mass f z i t a b * mass f z i t c d =
      ∑ p : Cube I × Cube I, indicator (plant f z i a b p.1) t *
        indicator (plant f z i c d p.2) t := by
  rw [Fintype.sum_prod_type]
  simp only [mass,sum_mul,mul_sum]
  rw [sum_comm]

theorem rank_one (hf : Rect f) (z : Cube I) (i : I) (t : Label r) :
    mass f z i t false false * mass f z i t true true =
      mass f z i t false true * mass f z i t true false := by
  rw [paired,paired]
  apply Fintype.sum_equiv (exchange z)
  rintro ⟨w,u⟩
  simp only [swap_first,swap_second]
  exact hf.product _ _ _ _ _

/-- One-sided estimate for the distinguishing advantage at an accepting leaf.
It avoids division by a transcript probability that might vanish. -/
theorem advantage {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (e : a*d = b*c) : a-d ≤ |a-b| + |a-c| := by
  by_cases h : a = 0
  · rw [h]
    exact le_trans (sub_nonpos.mpr hd) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hp := lt_of_le_of_ne ha (Ne.symm h)
  apply le_of_mul_le_mul_left _ hp
  by_cases h1 : b ≤ a
  · by_cases h2 : c ≤ a
    · rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h2)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · have ht := mul_le_mul_of_nonneg_left (le_abs_self (a-b)) ha
      have hu := mul_nonneg ha (abs_nonneg (a-c))
      nlinarith
  · have ht := mul_le_mul_of_nonneg_left (le_abs_self (a-c)) ha
    have hu := mul_nonneg ha (abs_nonneg (a-b))
    nlinarith

theorem mass_gap (hf : Rect f) (z : Cube I) (i : I) (t : Label r) :
    mass f z i t false false - mass f z i t true true ≤
      2 * (|bias (base f z) i t| + |bias (base f (flip i z)) i t|) := by
  have he := mass_bias f z i t
  have he' := mass_bias f (flip i z) i t
  simp only [flip_self,mass_selector,Bool.not_not] at he'
  have ht := advantage (mass_nn _ _ _ _ _ _) (mass_nn _ _ _ _ _ _)
    (mass_nn _ _ _ _ _ _) (mass_nn _ _ _ _ _ _) (rank_one hf z i t)
  cases h : z i <;> simp only [h,Bool.not_false,Bool.not_true] at he he'
  · rw [he,he',abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith
  · rw [he,he',abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith

end
end ShortcutComm.Info
