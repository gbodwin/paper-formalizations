import Pairs22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]

def Box.mul (z : ℝ) (b : Box U V) : Box U V := {b with c := z * b.c}
omit [Fintype U] [Fintype V] in
theorem at_mul (b : Box U V) (z : ℝ) (p : U × V) :
    (b.mul z).atP p = z * b.atP p := by
  have e : (b.mul z).hit p ↔ b.hit p := Iff.rfl
  simp only [Box.atP,e]
  split <;> simp [Box.mul]

def Prob (u : U → ℝ) := (∀ x, 0 ≤ u x) ∧ ∑ x, u x = 1
def vol (u : U → ℝ) (v : V → ℝ) (b : Box U V) :=
  ∑ x, ∑ y, u x * v y * |b.atP (x,y)|

theorem factored (u : U → ℝ) (v : V → ℝ) (b : Box U V) :
    vol u v b = |b.c| * (∑ x, if b.row x then u x else 0) *
      (∑ y, if b.col y then v y else 0) := by
  simp only [vol,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : b.row x <;> by_cases hy : b.col y <;> simp [Box.atP,Box.hit,hx,hy]
  ring

theorem vol_mul (u : U → ℝ) (v : V → ℝ) (z : ℝ) (b : Box U V) :
    vol u v (b.mul z) = |z| * vol u v b := by
  simp only [vol,at_mul,abs_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

def Bound (u : U → ℝ) (v : V → ℝ) (X : U × V → ℝ) (R : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (B : J → Box U V),
    (Fintype.card J : ℝ) ≤ R ∧ value B = X ∧ ∀ j, vol u v (B j) ≤ 1

variable {u : U → ℝ} {v : V → ℝ} {X Y : U × V → ℝ} {R S : ℝ}

theorem Bound.mono (h : Bound u v X R) (he : R ≤ S) : Bound u v X S := by
  obtain ⟨J,i,B,hc,hv,hm⟩ := h
  exact ⟨J,i,B,hc.trans he,hv,hm⟩

theorem Bound.add (h : Bound u v X R) (k : Bound u v Y S) :
    Bound u v (fun p => X p + Y p) (R+S) := by
  obtain ⟨J,i,B,hc,rfl,hm⟩ := h
  obtain ⟨K,l,C,kc,rfl,km⟩ := k
  refine ⟨J ⊕ K,inferInstance,Sum.elim B C,?_,?_,?_⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    exact add_le_add hc kc
  · funext p
    simp [value,Fintype.sum_sum_type]
  · rintro (j|j)
    · exact hm j
    · exact km j

theorem split_terms (hu : Prob u) (hv : Prob v) (A : I → Box U V) :
    Bound u v (value A) ((Fintype.card I:ℝ) + ∑ i, vol u v (A i)) := by
  let n := fun i => ⌊vol u v (A i)⌋₊ + 1
  have hn (i : I) : (0:ℝ) < n i := by unfold n; positivity
  let J := Σ i, Fin (n i)
  let B := fun j : J => (A j.1).mul (n j.1 : ℝ)⁻¹
  refine ⟨J,inferInstance,B,?_,?_,?_⟩
  · unfold J
    rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ i, (1 + vol u v (A i)) := by
        apply sum_le_sum
        intro i _
        have he : 0 ≤ vol u v (A i) := sum_nonneg fun x _ => sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hu.1 x) (hv.1 y)) (abs_nonneg _)
        simp only [Fintype.card_fin,n,Nat.cast_add,Nat.cast_one]
        linarith [Nat.floor_le he]
      _ = _ := by simp [sum_add_distrib]
  · funext p
    unfold value
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    simp only [B,at_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ (hn i).ne',one_mul]
  · intro j
    rw [show B j = _ from rfl,vol_mul,abs_of_pos (inv_pos.mpr (hn j.1)),inv_mul_le_iff₀ (hn j.1),mul_one]
    simpa [n] using (Nat.lt_floor_add_one (vol u v (A j.1))).le

theorem sum_vol (u : U → ℝ) (v : V → ℝ) (A : I → Box U V) :
    ∑ i, vol u v (A i) = ∑ x, ∑ y, u x * v y * ∑ i, |(A i).atP (x,y)| := by
  unfold vol
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [mul_sum]

theorem bounded (hu : Prob u) (hv : Prob v) {r : ℕ} (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r) (hd : depthTwo A)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ p, |value A p| ≤ C*√r) :
    Bound u v (value A) ((2+18*(C+1))*r) := by
  let t := (C+1)*√r
  have hpos : (0:ℝ) < √r := by positivity
  obtain ⟨J,inst,B,hj,h⟩ := local_sum A hr hi hd (show 0 < t by unfold t; positivity)
  have he (p : U × V) := h p (show |value A p| < t by unfold t; linarith [hb p])
  have eq : value B = value A := funext fun p => (he p).1
  rw [← eq]
  apply (split_terms hu hv B).mono
  rw [sum_vol]
  have hsum : (∑ x, ∑ y, u x * v y * ∑ i, |(B i).atP (x,y)|) ≤ 18*√r*t := by
    calc
      _ ≤ ∑ x, ∑ y, u x * v y * (18*√r*t) := sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (he _).2 (mul_nonneg (hu.1 _) (hv.1 _))
      _ = _ := by simp only [← sum_mul,← mul_sum,hv.2,hu.2,mul_one,one_mul]
  have hprod : 18*√r*t = 18*(C+1)*r := by
    unfold t
    rw [show 18*√r*((C+1)*√r) = 18*(C+1)*(√r^2) by ring,sq_sqrt (by positivity)]
  linarith [show (Fintype.card J:ℝ) ≤ 2*r by exact_mod_cast hj]
end Wrap
