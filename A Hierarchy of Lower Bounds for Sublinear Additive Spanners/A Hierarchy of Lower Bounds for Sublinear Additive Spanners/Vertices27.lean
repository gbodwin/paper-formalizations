import Double21
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


def power27 (k : ℕ) : ℝ := 2-1/2^k
theorem power27_ge (k : ℕ) : 1≤power27 k := by
  have h : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
  have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h
  unfold power27;norm_num at this ⊢;linarith

theorem half27 {k : ℕ} {a s : ℝ} (ha : 1≤a) (h : 2*a≤s) :
    2*a^power27 k≤s^power27 k ∧ s≤s^power27 k := by
  have g := power27_ge k
  have j := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) g
  rw [Real.rpow_one] at j
  constructor
  · apply le_trans _ (Real.rpow_le_rpow (by positivity) h (by linarith : 0≤power27 k))
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤s) g

theorem factor27 {k : ℕ} {s : ℝ} (hs : 1≤s) :
    (s*s)^power27 (k+1)=s*s*s^power27 k := by
  have p : 0<s := by linarith
  rw [← pow_two,← Real.rpow_natCast_mul p.le,← Real.rpow_natCast,
    ← Real.rpow_add p]
  congr 1
  unfold power27;rw [pow_succ];push_cast;ring

theorem vertices27 {k a s v : ℕ} (hl : 2≤l) (ha : 0<a) (h : 2*a≤s)
    (hv : (v:ℝ)≤2*(2*l:ℝ)^(k+1)*(a:ℝ)^power27 k) :
    ((2*(s*s)+((2*l-1)*(s*s*v)+l*(s*s*(a+a))*(1*(2*l-1)^(k+1)-1)) : ℕ) : ℝ)
      ≤ 2*(2*l:ℝ)^(k+2)*((s*s:ℕ):ℝ)^power27 (k+1) := by
  have hl' : (2:ℝ)≤l := by exact_mod_cast hl
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  have hs : (1:ℝ)≤s := by exact_mod_cast (show 1≤s by omega)
  obtain ⟨j,b⟩ := half27 (k:=k) ha' (by exact_mod_cast h : 2*(a:ℝ)≤s)
  let R := (2*(l:ℝ))^(k+1)*(s:ℝ)^power27 k
  have c : 2 ≤ R := by
    have p := one_le_pow₀ (n:=k+1) (by linarith : 1≤2*(l:ℝ))
    exact le_trans (by exact_mod_cast (show 2≤s by omega) : (2:ℝ)≤s)
      (b.trans (le_mul_of_one_le_left (by positivity) p))
  have vr : (v:ℝ)≤R := hv.trans (by unfold R;rw [mul_assoc,mul_left_comm];gcongr)
  have w : ((1*(2*l-1)^(k+1)-1:ℕ):ℝ)≤(2*(l:ℝ))^(k+1) := by
    exact_mod_cast (show 1*(2*l-1)^(k+1)-1≤(2*l)^(k+1) by
      rw [one_mul];exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) _))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [factor27 hs]
  have e : ((2*l-1:ℕ):ℝ)=2*l-1 := by rw [Nat.cast_sub (by omega)];push_cast;rfl
  have f : (a:ℝ)+a ≤ 2*(s:ℝ)^power27 k := by
    have : 2*(a:ℝ)≤s := by exact_mod_cast h
    linarith
  calc
    _ ≤ R*(s*s)+(((2*l-1:ℕ):ℝ)*(s*s*R)+l*(s*s*(2*(s:ℝ)^power27 k))*(2*(l:ℝ))^(k+1)) := by gcongr
    _ = _ := by rw [e,pow_succ _ (k+1)];unfold R;ring

end Tower
end
