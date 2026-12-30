import TailGirth
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Filter
theorem spaceTips {c b a : ℕ} {α : ℝ} (_hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (he : α*c < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (n : ℝ)^α ≤ (m : ℝ)^b ∧
      (∀ t : ℕ, (t:ℝ)+1 ≤ (n:ℝ)^η → m^c*(t+1) ≤ n) ∧
      ∀ u : ℕ, (u : ℝ) ≤ (n : ℝ)^η → u^a ≤ m := by
  obtain ⟨L,q⟩ := exists_nat_gt (max 0 (α/(b-α*c)))
  rw [max_lt_iff] at q
  have hl : 0<L := by exact_mod_cast q.1
  have y := (div_lt_iff₀ (sub_pos.mpr he)).mp q.2
  have u : α*((L*c+1:ℕ):ℝ) < ((L*b:ℕ):ℝ) := by push_cast;linarith
  obtain ⟨η,hη,h⟩ := round_scale (Nat.succ_pos (L*c)) (Nat.mul_pos hl hb) ha u
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with n g
  obtain ⟨m,i,j,z⟩ := g
  refine ⟨m^L,by rw [Nat.cast_pow,← pow_mul];exact j,?_,
    fun v h => (z v h).trans (Nat.le_self_pow hl.ne' _)⟩
  intro t h
  rw [← pow_mul]
  rw [pow_succ] at i
  exact (Nat.mul_le_mul_left _ ((Nat.le_self_pow ha.ne' (t+1)).trans
    (z (t+1) (by push_cast;exact h)))).trans i

theorem spacing {γ k : ℕ} (hg : 0<γ) (hk : 0<k)
    {c : ℝ} (hc : c < 2/((γ:ℝ)*k)^power (k+1)) :
    ∀ᶠ l : ℕ in atTop, c*(dist (l+1) γ k:ℝ)^power (k+1)<2*((2*l-1:ℕ):ℝ)^k := by
  obtain ⟨b,u,v⟩ := exists_between hc
  have e : Tendsto (fun l : ℕ => (2*l-1:ℕ)) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop (n+1)).mono fun l h => by omega)
  have j : Tendsto (fun l : ℕ => 1+(2:ℝ)/((2*l-1:ℕ):ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_natCast_atTop_atTop.comp e).const_div_atTop 2)
  have y : Tendsto (fun l : ℕ => c*(1+(2:ℝ)/((2*l-1:ℕ):ℝ))^k) atTop (nhds c) := by
    simpa using (tendsto_const_nhds (x:=c)).mul (j.pow k)
  obtain ⟨N,p⟩ := eventually_atTop.mp (coefficient hg hk v)
  filter_upwards [eventually_ge_atTop (N+1),y.eventually_lt_const u] with l hl m
  have w := p (l+1) (by omega)
  have a : 0<((2*l-1:ℕ):ℝ) := by exact_mod_cast (show 0<2*l-1 by omega)
  have r : ((2*(l+1)-1:ℕ):ℝ)=(1+(2:ℝ)/((2*l-1:ℕ):ℝ))*((2*l-1:ℕ):ℝ) := by
    rw [show 2*(l+1)-1=2*l-1+2 by omega,Nat.cast_add,Nat.cast_ofNat,add_mul,
      div_mul_cancel₀ _ a.ne',one_mul]
  rw [r,mul_pow] at w
  have z := mul_le_mul_of_nonneg_right m.le (Real.rpow_nonneg
    (by positivity : 0≤(dist (l+1) γ k:ℝ)) (power (k+1)))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0≤(1+(2:ℝ)/((2*l-1:ℕ):ℝ))^k)
  linarith

end Tower
end
