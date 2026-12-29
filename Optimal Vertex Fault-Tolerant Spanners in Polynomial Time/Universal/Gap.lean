import Universal.Error

namespace PolynomialVFT.Universal
open Real Chebyshev
open scoped Chebyshev

lemma prime_between {x y : ℝ} (hy : 0 ≤ y) (hle : y ≤ x) (ht : θ y < θ x) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ (p:ℝ) ≤ x := by
  by_contra! h
  apply ht.ne
  unfold Chebyshev.theta
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,b.trans (Nat.floor_mono hle)⟩,c⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,Nat.le_floor (le_of_not_gt fun hp =>
      (h p c hp).not_ge ((Nat.le_floor_iff (hy.trans hle)).mp b))⟩,c⟩⟩

lemma theta_gap {x y : ℝ} (hx : 1 ≤ x) (hl : 96000 ≤ log x)
    (hy : x / 2 ≤ y) (hy' : y ≤ x) (he : (x-y)*(100*log x) = x)
    (ha : |ψ x - x| * (1000*log x) ≤ x)
    (hb : |ψ y - y| * (1000*log y) ≤ y) : θ y < θ x := by
  have hp : 0 < x := by linarith
  have hL : log x ≤ 2*log y := by
    have h := log_le_log (by positivity) hy
    rw [log_div hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 : (x-ψ x)*(1000*log x) ≤ x := by
    rw [← abs_sub_comm] at ha
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith : 0 ≤ 1000*log x)).trans ha
  have h2 : (θ y-y)*(1000*log x) ≤ 2*x := by
    have hle := sub_le_sub_left (theta_le_psi y) y
    have hh : θ y-y ≤ |ψ y-y| := by linarith [le_abs_self (ψ y-y)]
    refine (mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ 1000*log x)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hL (abs_nonneg (ψ y-y)),hb,hy']
  by_contra! h
  linarith only [h1,h2,he,powers_error hx hl,hp,
    mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1000*log x)]

lemma clog_bound {n : ℕ} (hn : 2 ≤ n) :
    (↑(2*Nat.clog 2 n+2) : ℝ) ≤ 4*log n+4 := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have hh := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (show Nat.clog 2 n - 1 < Nat.clog 2 n by omega)
  have h := log_lt_log (by positivity : (0:ℝ) < 2^(Nat.clog 2 n - 1))
    (by exact_mod_cast hh : (2:ℝ)^(Nat.clog 2 n - 1) < n)
  rw [log_pow] at h
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 n-1))
  rw [Nat.cast_sub hp] at h ht
  push_cast at *
  linarith only [h,ht]

theorem short_interval (h : Estimate) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (n-p)*(2*Nat.clog 2 n+2) ≤ p := by
  obtain ⟨X,hX⟩ := eventually_scaled h
  obtain ⟨m,hm⟩ := exists_nat_gt (2*X)
  refine ⟨m+2,fun n hn => ?_⟩
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hx,hl,ha⟩ := hX n (by linarith)
  have hL : 0 < 100*log n := by linarith
  let y : ℝ := n - n/(100*log n)
  have hy : (n:ℝ)/2 ≤ y := by
    have hh : (n:ℝ)/(100*log n) ≤ n/2 :=
      div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
    unfold y
    linarith
  have hy' : y ≤ n := sub_le_self _ (div_nonneg hp.le hL.le)
  have he : ((n:ℝ)-y)*(100*log n) = n := by
    rw [show (n:ℝ)-y = n/(100*log n) by unfold y;ring,div_mul_cancel₀ _ hL.ne']
  obtain ⟨p,hp',hlo,hhi⟩ := prime_between (by linarith : 0 ≤ y) hy'
    (theta_gap hx hl hy hy' he ha (hX y (by linarith)).2.2)
  have hpn : p ≤ n := by exact_mod_cast hhi
  refine ⟨p,hp',hpn,?_⟩
  have hb : (↑(2*Nat.clog 2 n+2) : ℝ) ≤ 100*log n / 2 :=
    (clog_bound (by omega : 2 ≤ n)).trans (by linarith)
  have hh := mul_le_mul (sub_le_sub_left hlo.le (n:ℝ)) hb (by positivity) (sub_nonneg.mpr hy')
  have he' : ((n-p:ℕ):ℝ) * ↑(2*Nat.clog 2 n+2) ≤ (p:ℝ) := by
    rw [Nat.cast_sub hpn]
    linarith only [hh,he,hy,hlo]
  exact_mod_cast he'

end PolynomialVFT.Universal
