import Hierarchy.FullLocal
set_option autoImplicit false
namespace Hierarchy.Upper.FullBlock
open Filter Topology
noncomputable section
variable {K R e d : ℕ}

def fee (K R d : ℕ) :=
  if K*width R K*(R*(R+6)+2) ≤ 4*d then 0 else 4*K*width R K

def rate (K R d : ℕ) : ℝ := 4*(K:ℝ) + (fee K R d:ℝ)/d

def bound (K R d : ℕ) : ℝ :=
  if d ≤ R^K then sharpTarget K R d else d + rate K R d * ((d:ℝ)/R)

theorem fixed_limit (K R : ℕ) :
    Tendsto (rate K R) atTop (𝓝 (4*(K:ℝ))) := by
  apply (tendsto_const_nhds (x := 4*(K:ℝ)) (f := (atTop : Filter ℕ))).congr'
  filter_upwards [eventually_ge_atTop (K*width R K*(R*(R+6)+2))] with d hd
  have h : K*width R K*(R*(R+6)+2) ≤ 4*d := by omega
  simp [rate,fee,h]

theorem settle (hr : 4 ≤ R) (hk : 2 ≤ K)
    (h : R*width R K*e ≤ (4*K*width R K - saving R K)*d +
        4*K*width R K*width R K) :
    R*e ≤ 4*K*d + fee K R d := by
  have aux := cover hr K
  have q : saving R K ≤ 4*K*width R K :=
    aux.trans (Nat.mul_le_mul_right _ (by omega))
  have eq := congrArg (· * d) (Nat.sub_add_cancel q)
  rw [Nat.add_mul] at eq
  apply Nat.le_of_mul_le_mul_left _ (positive hr K)
  unfold fee
  split
  · rename_i large
    have pay : 4*K*width R K*width R K ≤ saving R K*d := by
      simpa only [width,saving] using
        (show 4*K*width R K*((R*(R+6)+2)*(R+3)^(K-2)) ≤ 16*(R+3)^(K-2)*d by
          linarith only [Nat.mul_le_mul_right (4*(R+3)^(K-2)) large])
    linarith only [eq,h,pay]
  · linarith only [eq,h,Nat.zero_le (saving R K*d)]

theorem as_real (hr : 4 ≤ R) (hd : 0 < d) (h : R*e ≤ 4*K*d + fee K R d) :
    (e:ℝ) ≤ rate K R d * ((d:ℝ)/R) := by
  have hp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc,le_div_iff₀' hp,rate,add_mul,div_mul_cancel₀ _ dp.ne']
  exact_mod_cast h
end
end Hierarchy.Upper.FullBlock
