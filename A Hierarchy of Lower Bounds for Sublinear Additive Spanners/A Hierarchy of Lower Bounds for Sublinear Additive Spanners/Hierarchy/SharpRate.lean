import Hierarchy.SharpLocal
set_option autoImplicit false
namespace Hierarchy.Upper.Peel
open Filter Topology
noncomputable section
variable {K R d e : ℕ}

def root (K d : ℕ) := (d:ℝ)^((K:ℝ)⁻¹)

def rateAt (K : ℕ) (x : ℝ) :=
  4*(K:ℝ)*(1+5/(x-3))*(1+1/x)^(K-1)

def coefficient (K d : ℕ) :=
  if 4^K ≤ d then rateAt K (root K d) else (cost 4 K:ℝ)

theorem limit (hk : 2 ≤ K) :
    Tendsto (coefficient K) atTop (𝓝 (4*(K:ℝ))) := by
  have h : Tendsto (root K) atTop atTop :=
    power_growth (show 0 < (K:ℝ)⁻¹ by positivity)
  have t : Tendsto (fun d => root K d - 3) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [h.eventually (eventually_ge_atTop (y+3))] with d hd
    exact le_sub_iff_add_le.mpr hd
  have a : Tendsto (fun d => (1:ℝ)+5/(root K d-3)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (t.const_div_atTop (5:ℝ))
  have b : Tendsto (fun d => (1:ℝ)+1/root K d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (h.const_div_atTop (1:ℝ))
  have g : Tendsto (fun d => rateAt K (root K d)) atTop (𝓝 (4*(K:ℝ))) := by
    simpa [rateAt] using (a.const_mul (4*(K:ℝ))).mul (b.pow (K-1))
  apply g.congr'
  filter_upwards [eventually_ge_atTop (4^K:ℕ)] with d hd
  simp [coefficient,hd]

theorem bounds (hk : 2 ≤ K) (hd : 4^K ≤ d) :
    4 ≤ root K d ∧ root K d ^ K = d := by
  have g : root K d ^ K = d := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  refine ⟨le_of_pow_le_pow_left₀ (show K ≠ 0 by omega) (by unfold root; positivity) ?_,g⟩
  rw [g]
  exact_mod_cast hd

theorem major (hk : 2 ≤ K) (hd : 4^K ≤ d) : 4*(K:ℝ) ≤ coefficient K d := by
  have h := (bounds hk hd).1
  have pc : 0 < root K d - 3 := by linarith
  rw [coefficient,ite_eq_left hd,rateAt]
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 4*(K:ℝ)*(1+5/(root K d-3)))
    (one_le_pow₀ (show 1 ≤ 1+1/root K d by have : 0 < root K d := by linarith
                                           exact le_add_of_nonneg_right (by positivity))))
  have : 0 < root K d - 3 := by linarith
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem ceiling (hk : 2 ≤ K) (hd : 4^K ≤ d) (hr : d ≤ R^K) :
    let ℓ := ⌈root K d⌉₊
    4 ≤ ℓ ∧ ℓ ≤ R ∧ d ≤ ℓ^K := by
  let x := root K d
  obtain ⟨h,g⟩ := bounds hk hd
  have l := Nat.le_ceil x
  have u : x ≤ R := le_of_pow_le_pow_left₀ (show K ≠ 0 by omega) (by positivity)
    (by unfold x; rw [g];exact_mod_cast hr)
  have v := pow_le_pow_left₀ (show 0 ≤ x by unfold x; linarith) l K
  change root K d ^ K ≤ _ at v
  rw [g] at v
  exact ⟨by exact_mod_cast h.trans l, Nat.ceil_le.mpr u, by exact_mod_cast v⟩

theorem convert (hk : 2 ≤ K) (hd : 4^K ≤ d) {ℓ : ℕ} (hl : 4 ≤ ℓ)
    (lo : root K d ≤ ℓ) (up : (ℓ:ℝ) ≤ root K d + 1) (h : e ≤ cost ℓ K) :
    (e:ℝ) ≤ coefficient K d * (d:ℝ)^(1-1/(K:ℝ)) := by
  let x := root K d
  have a : 4 ≤ x := (bounds hk hd).1
  have b : 0 < x := by linarith
  have c : 0 < x-3 := by linarith
  have f : (4:ℝ) ≤ ℓ := by exact_mod_cast hl
  have t : (0:ℝ) < ℓ := by linarith
  have u : (0:ℝ) < (ℓ:ℝ)-3 := by linarith
  have v := Nat.cast_le (α := ℝ) |>.mpr ((Nat.mul_le_mul_left (ℓ*(ℓ-3)) h).trans (cost_bound hl hk))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ ℓ)] at v
  push_cast at v
  have l : (e:ℝ) ≤ 4*K*(1+5/((ℓ:ℝ)-3))*(ℓ:ℝ)^(K-1) := by
    apply le_of_mul_le_mul_left _ (mul_pos t u)
    apply v.trans
    rw [show (ℓ:ℝ)^K=(ℓ:ℝ)^(K-1)*ℓ by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ K)]]
    field_simp
    exact le_of_eq (by ring)
  have r : (d:ℝ)^(1-1/(K:ℝ)) = x^(K-1) := by
    have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from (show 0 < 4^K by positivity).trans_le hd)
    rw [Real.rpow_sub hd',Real.rpow_one,one_div]
    change (d:ℝ) / x = _
    rw [div_eq_iff b.ne',← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ K)]
    exact (bounds hk hd).2.symm
  rw [coefficient,ite_eq_left hd,rateAt,r,mul_assoc (4*K*(1+5/(root K d-3))),← mul_pow]
  apply l.trans
  change _ ≤ 4*(K:ℝ)*(1+5/(x-3))*((1+1/x)*x)^(K-1)
  rw [add_mul (1:ℝ),one_mul,one_div,inv_mul_cancel₀ b.ne']
  gcongr
end
end Hierarchy.Upper.Peel
