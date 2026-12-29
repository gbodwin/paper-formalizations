import Unlayered.Ports
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Unlayered.Base

/-- Definition 4 with zero coefficients discarded. -/
def Strong (W : Set (ℤ × ℤ)) : Prop :=
  ∀ v ∈ W, ∀ (n : ℕ) (u : Fin n → ℤ × ℤ) (a : Fin n → ℝ),
    (∀ j, u j ∈ W) → ∑ j, |a j| ≤ 1 →
    ∑ j, a j * (u j).1 = (v.1 : ℝ) → ∑ j, a j * (u j).2 = (v.2 : ℝ) →
    ∀ j, a j ≠ 0 → u j = v

/-- A strict supporting functional simultaneously bounds both orientations. -/
def Exposes (W : Set (ℤ × ℤ)) (v : ℤ × ℤ) (a b : ℤ) :=
  0 < a*v.1 + b*v.2 ∧
  ∀ u ∈ W, -(a*v.1 + b*v.2) < a*u.1 + b*u.2 ∧
    a*u.1 + b*u.2 ≤ a*v.1 + b*v.2 ∧
    (a*u.1 + b*u.2 = a*v.1 + b*v.2 → u = v)

theorem strong_of_exposed {W : Set (ℤ × ℤ)}
    (he : ∀ v ∈ W, ∃ a b, Exposes W v a b) : Strong W := by
  intro v hv n u f hu hf hx hy j hj
  obtain ⟨a,b,hpos,h⟩ := he v hv
  let L (z : ℤ × ℤ) : ℝ := (a : ℝ) * z.1 + (b : ℝ) * z.2
  have hp : 0 < L v := by unfold L; exact_mod_cast hpos
  have bound (k : Fin n) : |L (u k)| ≤ L v := by
    obtain ⟨h₁,h₂,_⟩ := h _ (hu k)
    apply abs_le.mpr
    unfold L
    exact ⟨by exact_mod_cast h₁.le, by exact_mod_cast h₂⟩
  have est (k : Fin n) : f k * L (u k) ≤ |f k| * L v := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound k) (abs_nonneg _)
  by_contra hne
  have hlt : |L (u j)| < L v := by
    obtain ⟨h₁,h₂,h₃⟩ := h _ (hu j)
    apply abs_lt.mpr
    unfold L
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂.lt_of_ne (fun e => hne (h₃ e))⟩
  have strict : f j * L (u j) < |f j| * L v := by
    apply (le_abs_self _).trans_lt
    rw [abs_mul]
    exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hj)
  have eq : ∑ k, f k * L (u k) = L v := by
    unfold L
    simp_rw [mul_add, mul_left_comm (f _) (a : ℝ), mul_left_comm (f _) (b : ℝ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => est k)
    ⟨j, Finset.mem_univ _, strict⟩
  rw [eq, ← Finset.sum_mul] at hh
  exact hh.not_ge (by simpa using mul_le_mul_of_nonneg_right hf hp.le)

open Inner

def innerSet (r c : ℤ) : Set (ℤ × ℤ) :=
  {u | ∃ j, Valid c j ∧ u = (X r c j, Y c j)}

/-- Use the midpoint of the two supporting slopes to expose a single vector. -/
theorem innerExposes {r c i : ℤ} (hr : 2*c ≤ r) (hi : Valid c i) :
    Exposes (innerSet r c) (X r c i, Y c i) (2*i-1) 2 := by
  have pos (j : ℤ) (hj : Valid c j) : 0 < (2*i-1) * X r c j + 2 * Y c j := by
    have h₁ := (X_bounds hj hr).1
    have h₂ := (Y_bounds hj).1
    have ha := hi.1
    have hb := hi.2
    have hm := mul_pos (by omega : 0 < 2*i-1) (by omega : 0 < X r c j)
    omega
  refine ⟨pos i hi, ?_⟩
  rintro _ ⟨j,hj,rfl⟩
  dsimp only
  have e : (2*i-1)*X r c i + 2*Y c i - ((2*i-1)*X r c j + 2*Y c j) = (j-i)^2 := by
    unfold X
    linarith only [parabola c i j]
  refine ⟨by linarith [pos i hi, pos j hj], by linarith [sq_nonneg (j-i)], ?_⟩
  intro he
  have he' : (j-i)^2 = 0 := by linarith only [he,e]
  have : j = i := sub_eq_zero.mp (sq_eq_zero_iff.mp he')
  rw [this]

theorem innerStrong {r c : ℤ} (hr : 2*c ≤ r) : Strong (innerSet r c) := by
  apply strong_of_exposed
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨_,_,innerExposes hr hj⟩

/-- Lemma 2 in slope form, including maximality and Lemma 3.4. -/
theorem endpoint {w h r sx sy dx dy : ℤ} (hw : 4*r ≤ w)
    (hs : 1 ≤ sx) (hs' : 2*sx ≤ r) (ht : 1 ≤ sy) (ht' : 2*sy ≤ h)
    (hd : r ≤ 2*dx) (hd' : dx ≤ r) (hy : 0 ≤ dy)
    (hslope : 2*w*dy ≤ h*dx) :
    ∃ k : ℤ, 0 < k ∧ w-r ≤ sx+k*dx ∧ sx+k*dx ≤ w ∧
      1 ≤ sy+k*dy ∧ sy+k*dy ≤ h ∧ w < sx+(k+1)*dx ∧
      w ≤ 2*k*r ∧ k*r ≤ 2*w := by
  have hd₀ : 0 < dx := by omega
  let k := (w-sx) / dx
  have ha : sx+k*dx ≤ w := by
    have := Int.emod_nonneg (w-sx) hd₀.ne'
    have := Int.emod_add_mul_ediv (w-sx) dx
    unfold k
    rw [mul_comm _ dx]
    omega
  have hb : w < sx+(k+1)*dx := by
    have h₁ := Int.emod_lt_of_pos (w-sx) hd₀
    have h₂ := Int.emod_add_mul_ediv (w-sx) dx
    unfold k
    rw [add_mul, mul_comm _ dx]
    linarith
  have hk : 0 < k := by
    by_contra! he
    linarith [mul_nonpos_of_nonpos_of_nonneg he hd₀.le]
  have hy' : sy+k*dy ≤ h := by
    apply Int.le_of_mul_le_mul_right _ hd₀
    linarith [mul_le_mul_of_nonneg_right ht' hd₀.le,
      mul_le_mul_of_nonneg_right (show k*dx ≤ w by omega) hy]
  refine ⟨k,hk,by linarith,ha,by linarith [mul_nonneg hk.le hy],hy',hb,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hd' hk.le]
  · linarith [mul_le_mul_of_nonneg_left hd hk.le]

/-- Proposition 4. The extra step overshoots w, even when dx = r/2. -/
theorem horizontal {w r sx dx k : ℤ} (hs : 1 ≤ sx) (hs' : 2*sx ≤ r)
    (hd : r ≤ 2*dx) (hdvd : dx ∣ w - r/2)
    (ha : sx+k*dx ≤ w) (hb : w < sx+(k+1)*dx) :
    k*dx = w - r/2 := by
  obtain ⟨l,hl⟩ := hdvd
  have hd₀ : 0 < dx := by omega
  have h : k = l := by
    rcases lt_trichotomy k l with h|h|h
    · have := mul_le_mul_of_nonneg_right (show k+1 ≤ l by omega) hd₀.le
      rw [mul_comm dx] at hl
      omega
    · exact h
    · have := mul_le_mul_of_nonneg_right (show l+1 ≤ k by omega) hd₀.le
      rw [add_mul,one_mul] at this
      rw [mul_comm dx] at hl
      omega
  rw [h,hl,mul_comm]

end Unlayered.Base
