import Limit2
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Real

theorem chooseHeight {x y T s : ℝ} (hy : 1≤y) (ht : 1≤T)
    (sq : s^2=x*y) (large : 30*T*y≤s) :
    ∃ h : ℕ, T*(h+9)*y≤2*s/3 ∧ x≤3*T*s*(h+9) ∧ 1≤s := by
  have p : 0<3*T*y := by positivity
  have z : 0<s := lt_of_lt_of_le (by positivity) large
  let h := ⌊s/(3*T*y)⌋₊
  have lo : (h:ℝ)*(3*T*y)≤s := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have hi : s<((h:ℝ)+1)*(3*T*y) := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  refine ⟨h,by linarith,?_,?_⟩
  · have u := mul_lt_mul_of_pos_left hi z
    apply le_of_mul_le_mul_right _ (by linarith : 0<y)
    nlinarith only [sq,u,show 0≤T*s*y by positivity]
  nlinarith

theorem logFloor {z : ℝ} (hz : 0≤z) :
    ∃ m : ℕ, 0<m ∧ log m≤z ∧ z≤log m+1 := by
  let m := ⌊exp z⌋₊
  have p : 1≤m := Nat.le_floor (by simpa using one_le_exp_iff.mpr hz)
  have q : 1≤(m:ℝ) := by exact_mod_cast p
  have a : (m:ℝ)≤exp z := Nat.floor_le (by positivity)
  have b : exp z < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m,p,(log_le_iff_le_exp (by positivity)).mpr a,?_⟩
  rw [← exp_le_exp,exp_add,exp_log (by positivity : 0<(m:ℝ))]
  have j := add_one_le_exp (1:ℝ)
  nlinarith

theorem logWindow {x y s T C : ℝ} {h : ℕ} (hy : 1≤y) (ht : 1≤T) (hs : 3≤s)
    (sq : s^2=x*y) (u : T*(h+9)*y≤2*s/3) (v : x≤3*T*s*(h+9))
    (lo : (h:ℝ)+9 ≤ C) (hi : C ≤ T*(h+9)) :
    ∃ m : ℕ, 0<m ∧ T*(h+9)*y≤log m ∧ C*log m≤x ∧ x≤C*(log m+1) ∧ log m≤3*T*s := by
  have p : 0<C := lt_of_lt_of_le (by positivity) lo
  have a : 3*s/2*C≤x := by
    apply le_of_mul_le_mul_right _ (by linarith : 0<y)
    have b := (mul_le_mul_of_nonneg_right hi (by positivity : 0≤y)).trans u
    nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤s by linarith),sq]
  have b : 3*s/2≤x/C := (le_div_iff₀ p).mpr a
  have c : x/C≤3*T*s := (div_le_iff₀ p).mpr (v.trans (mul_le_mul_of_nonneg_left lo (by positivity)))
  obtain ⟨m,g,j,k⟩ := logFloor (by linarith : 0≤x/C)
  exact ⟨m,g,by linarith,by rw [mul_comm];exact (le_div_iff₀ p).mp j,
    by rw [mul_comm];exact (div_le_iff₀ p).mp k,j.trans c⟩

end Tower
end
