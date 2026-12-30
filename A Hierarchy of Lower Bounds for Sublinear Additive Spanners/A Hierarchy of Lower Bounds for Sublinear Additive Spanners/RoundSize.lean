import Pad27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Fintype
variable {m p k : ℕ}
theorem scaleVertex {B z : ℝ} (b : 0≤B) (g : 1≤z)
    (hm : 0<m) (e : m≤p) (h : (d:ℝ)≤B*(m:ℝ)^z) (u : 2*m≤d) :
    (d:ℝ)+2*((p-m:ℕ):ℝ) ≤ B*(p:ℝ)^z := by
  have v : (m:ℝ)≤p := by exact_mod_cast e
  have j : 2*(m:ℝ)≤d := by exact_mod_cast u
  have y : 0<(p:ℝ) := by exact_mod_cast (hm.trans_le e)
  have x : 0<(m:ℝ) := by positivity
  have a := Real.rpow_le_rpow x.le v (sub_nonneg.mpr g)
  have c : (m:ℝ)^z * p ≤ (p:ℝ)^z*m := by
    rw [Real.rpow_sub x,Real.rpow_one,Real.rpow_sub y,Real.rpow_one] at a
    exact (div_le_div_iff₀ x y).mp a
  rw [Nat.cast_sub e]
  apply le_of_mul_le_mul_right _ x
  nlinarith only [mul_le_mul_of_nonneg_left c b,mul_le_mul_of_nonneg_right h y.le,
    mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr j)]

def Rounded (l : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | 0,p,q,_,_ => q=p*p
  | k+1,p,Q,D,T => ∃ (F : Alphabet l) (q : ℕ),
      F.modulus=Nat.sqrt p ∧ Q=F.modulus^2*q ∧
      (F.modulus:ℝ)≤card (Label F)*D ∧ (p:ℝ)≤(F.modulus:ℝ)^2*T ∧
      Rounded l k (card (Label F)) q D T

theorem roundedLoss {q : ℕ} {D T : ℝ} (s : Rounded l k p q D T) :
    (p:ℝ)^2≤q*(D*T)^(2*k) := by
  induction k generalizing p q with
  | zero => rw [Rounded] at s;simp [s,pow_two]
  | succ k ih =>
    rw [Rounded] at s
    obtain ⟨F,q,_,rfl,u,v,w⟩ := s
    let a : ℝ := card (Label F)
    calc
      _ ≤ ((F.modulus:ℝ)^2*T)^2 := pow_le_pow_left₀ (by positivity) v _
      _ = (F.modulus:ℝ)^2*(F.modulus:ℝ)^2*T^2 := by ring
      _ ≤ (F.modulus:ℝ)^2*(a*D)^2*T^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) u _) (by positivity)) (sq_nonneg _)
      _ = (F.modulus:ℝ)^2*a^2*(D*T)^2 := by ring
      _ ≤ (F.modulus:ℝ)^2*(q*(D*T)^(2*k))*(D*T)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ih w) (by positivity)) (sq_nonneg _)
      _ = _ := by rw [Nat.mul_succ,pow_add];push_cast;ring

end Tower
end
