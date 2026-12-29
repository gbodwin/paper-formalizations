import Extension.Tables
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Consequences
noncomputable section

def Upper (a b C : ℝ) (d : ℕ) :=
  ∀ n s : ℕ, d ≤ s → s ≤ n → ∀ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)), S.card = s →
    ∃ M, Spans G M (S ×ˢ S) 0 ∧ (M.edgeFinset.card : ℝ) ≤ C*((n : ℝ)^a*(s : ℝ)^b)

variable {a b C L : ℝ} {d : ℕ}

theorem lineFamily : Family 1 0 2 2 := by
  intro n s hs sn
  have space : feasible true n s := ⟨hs,sn⟩
  obtain ⟨P,hp,hard⟩ := ends (hs.trans sn) true s space 0
  have t : Target true n s 0 (n : ℝ) 2 := pad (Threshold.line n) (by norm_num) space
    (by simp) hp (fun H h => by exact_mod_cast hard H h)
  obtain ⟨G,Q,⟨S,sz,rfl⟩,h⟩ := t
  exact ⟨G,S,sz,fun M hm => by simpa using h M hm⟩

lemma exponent (hd : 2 ≤ d) (hc : 0 < C) (up : Upper a b C d) : 1 ≤ a := by
  by_contra! ha
  have hd' : 0 < d := by omega
  let K := 2*C*(d:ℝ)^b
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max (d : ℝ) (K^(1/(1-a))))
  have nd : d ≤ n := by exact_mod_cast ((le_max_left ..).trans_lt hn).le
  have np : 0 < (n:ℝ) := by exact_mod_cast hd'.trans_le nd
  obtain ⟨G,S,sz,lo⟩ := lineFamily n d hd nd
  obtain ⟨M,hM,lim⟩ := up n d le_rfl nd G S sz
  have low := (lo M hM).trans (mul_le_mul_of_nonneg_left lim (by norm_num))
  rw [Real.rpow_one,Real.rpow_zero,mul_one] at low
  have e : 0 < 1-a := by linarith
  have high := Real.rpow_lt_rpow (by positivity : 0 ≤ K^(1/(1-a)))
    ((le_max_right ..).trans_lt hn) e
  rw [← Real.rpow_mul kp.le,div_mul_cancel₀ _ e.ne',Real.rpow_one] at high
  have bad := mul_lt_mul_of_pos_left high (by positivity : 0 < (n:ℝ)^a)
  rw [← Real.rpow_add np,show a+(1-a)=1 by ring,Real.rpow_one] at bad
  apply bad.not_ge
  exact low.trans_eq (by unfold K; ring)

theorem product (hd : 2 ≤ d) (hc : 0 < C) (up : Upper a b C d)
    {n s : ℕ} (hs : d ≤ s) (sn : s ≤ n) :
    (n:ℝ)*s ≤ 4*C*((n:ℝ)^a*(s:ℝ)^b) := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have np := sp.trans_le (show (s:ℝ) ≤ n by exact_mod_cast sn)
  obtain ⟨G,S,sz,lo⟩ := cliqueFamily s s (hd.trans hs) le_rfl
  obtain ⟨M,hM,lim⟩ := up s s hs le_rfl G S sz
  have low := (lo M hM).trans (mul_le_mul_of_nonneg_left lim (by norm_num))
  rw [Real.rpow_zero,one_mul,Real.rpow_two,sq] at low
  have rat := Real.rpow_le_rpow sp.le (show (s:ℝ) ≤ n by exact_mod_cast sn)
    (sub_nonneg.mpr (exponent hd hc up))
  rw [Real.rpow_sub sp,Real.rpow_sub np,Real.rpow_one,Real.rpow_one] at rat
  have r := (div_le_div_iff₀ sp np).mp rat
  apply le_of_mul_le_mul_right _ sp
  calc
    _ = (n:ℝ)*(s*s) := by ring
    _ ≤ (n:ℝ)*(4*(C*((s:ℝ)^a*(s:ℝ)^b))) := mul_le_mul_of_nonneg_left low np.le
    _ = (4*C*(s:ℝ)^b)*((s:ℝ)^a*n) := by ring
    _ ≤ (4*C*(s:ℝ)^b)*((n:ℝ)^a*s) := mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by ring

theorem simple_law (hd : 2 ≤ d) (hc : 0 < C) 
    (up : Upper a b C d) (lo : Family a b L d) :
    Family (2/3) (4/3) (4*C*L) d := by
  intro n s hs sn
  obtain ⟨G,S,sz,hard⟩ := lo n s hs sn
  refine ⟨G,S,sz,?_⟩
  intro M hM
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have np := sp.trans_le (show (s:ℝ) ≤ n by exact_mod_cast sn)
  calc
    _ = (n:ℝ)^(2/3:ℝ)*((s:ℝ)^(1/3:ℝ)*s) := by
      rw [show (4/3:ℝ) = 1/3+1 by norm_num,Real.rpow_add sp,Real.rpow_one]
    _ ≤ (n:ℝ)^(2/3:ℝ)*((n:ℝ)^(1/3:ℝ)*s) := by
      gcongr
    _ = (n:ℝ)*s := by rw [← mul_assoc,← Real.rpow_add np,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
    _ ≤ _ := (product hd hc up hs sn).trans
      ((mul_le_mul_of_nonneg_left (hard M hM) (by positivity : (0:ℝ) ≤ 4*C)).trans_eq
        (by ring))
end
end Consequences
