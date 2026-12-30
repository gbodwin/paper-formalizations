import OnlineReachabilityPreservers.LatePowers
import OnlineReachabilityPreservers.OnlineBound

/-! Calibrate the window to absorb the two constant multiples of the
squared product of the means. The remaining first power comes only
from the degree window. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset
theorem substitute {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hb₀ : 2/3 ≤ b) (hb₁ : b ≤ 3/4) :
    ∃ K > 0, ∀ {ℓ d h t : ℝ}, 0 < ℓ → 0 < d → 0 ≤ h → 0 < t → h ≤ 3*t →
      A*(ℓ^2*d^2 +
        ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*h^((2*b+1)/(2*b)) +
        ℓ^(1/b)*d^2*h^((4*b-2*b^2-1)/b^2)) + B*(ℓ^2*d^2+ℓ^(3/2:ℝ)*d^2*h^(5/4:ℝ)) ≤
      (A+B)*(ℓ^2*d^2) + K*(
        ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*t^((2*b+1)/(2*b)) +
        ℓ^(1/b)*d^2*t^((4*b-2*b^2-1)/b^2) + ℓ^(3/2:ℝ)*d^2*t^(5/4:ℝ)) := by
  let s := (2*b+1)/(2*b)
  let w := (4*b-2*b^2-1)/b^2
  let c₂ := A*(3:ℝ)^s
  let c₃ := A*(3:ℝ)^w
  let c₄ := B*(3:ℝ)^(5/4:ℝ)
  let K := 1+c₂+c₃+c₄
  have c2 : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have c3 : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have c4 : 0 ≤ c₄ := by dsimp only [c₄]; positivity
  have Kp : 0 < K := by dsimp only [K]; linarith
  have k₂ : c₂ ≤ K := by dsimp only [K]; linarith
  have k₃ : c₃ ≤ K := by dsimp only [K]; linarith
  have k₄ : c₄ ≤ K := by dsimp only [K]; linarith
  have hb : 0 < b := by linarith
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hw : 0 ≤ w := by
    have pos : 0 ≤ (1-b)*(2*b-1) := mul_nonneg (by linarith) (by linarith)
    have h : (4*b-2*b^2-1) = b+(1-b)*(2*b-1) := by ring
    unfold w
    rw [h]
    exact div_nonneg (add_nonneg hb.le pos) (sq_nonneg _)
  refine ⟨K,Kp,?_⟩
  intro ℓ d h t hℓ hd hh ht hcap
  let f₂ := ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))
  let f₃ := ℓ^(1/b)*d^2
  let f₄ := ℓ^(3/2:ℝ)*d^2
  have f2 : 0 ≤ f₂ := by dsimp only [f₂]; positivity
  have f3 : 0 ≤ f₃ := by dsimp only [f₃]; positivity
  have f4 : 0 ≤ f₄ := by dsimp only [f₄]; positivity
  have shift {f x c : ℝ} (hf : 0 ≤ f) (hx : 0 ≤ x) (hc : 0 ≤ c)
      (hK : c*(3:ℝ)^x ≤ K) : c*(f*h^x) ≤ K*(f*t^x) := calc
    _ ≤ c*(f*(3*t)^x) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh hcap hx) hf) hc
    _ = (c*(3:ℝ)^x)*(f*t^x) := by rw [Real.mul_rpow (by norm_num) ht.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (mul_nonneg hf (Real.rpow_nonneg ht.le _))
  change A*(ℓ^2*d^2+f₂*h^s+f₃*h^w)+B*(ℓ^2*d^2+f₄*h^(5/4:ℝ)) ≤
    (A+B)*(ℓ^2*d^2)+K*(f₂*t^s+f₃*t^w+f₄*t^(5/4:ℝ))
  nlinarith only [shift f2 hs hA.le k₂, shift f3 hw hA.le k₃,
    shift f4 (by norm_num : (0:ℝ) ≤ 5/4) hB.le k₄]

theorem from_counts {a b X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (ha₀ : 29/40 ≤ a) (ha₁ : a < 3/4) (hb₀ : 2/3 ≤ b) (hb₁ : b ≤ 701/1000)
    (hβ₀ : 2/3 ≤ onlineExponentStep b) (hβ₁ : onlineExponentStep b ≤ 701/1000) :
    ∃ B > 0, ∀ (n p M L D : ℕ), 0 < n → 0 < p → 0 < M →
      M ≤ p*L → M ≤ n*D → M^3 ≤ 2048*(n*p)^2 →
      (∀ (h : ℕ), 0 < h → h ≤ L → h ≤ D → h*p ≤ M → h*n ≤ M →
        40960*n^2*p^2 ≤ (h+1)*M^3 →
        let ℓ : ℝ := (M:ℝ)/p
        let d : ℝ := (M:ℝ)/n
        let t : ℝ := h
        ∃ Q : ℕ, (h+1)*M^7 ≤ (40*2048^2)*n^4*p^3*Q ∧
          (Q:ℝ)/(p:ℝ) ≤
            X*(ℓ^2*d^2 +
              ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*t^((2*b+1)/(2*b)) +
              ℓ^(1/b)*d^2*t^((4*b-2*b^2-1)/b^2)) +
            Y*(ℓ^2*d^2+ℓ^(3/2:ℝ)*d^2*t^(5/4:ℝ))) →
      (M:ℝ) ≤ B*onlineRate (3/4) (onlineExponentStep b) n p := by
  let α := (3/4:ℝ)
  let β := onlineExponentStep b
  have βhi : β ≤ 3/4 := by linarith
  have bwide : b ≤ 3/4 := by linarith
  have αhi : α ≤ 3/4 := le_rfl
  obtain ⟨K, hK, upper⟩ := substitute (a := a) hX hY hb₀ bwide
  let W : ℝ := 40*2048^2
  have hpW : 0 < W := by norm_num [W]
  obtain ⟨N, hN⟩ := exists_nat_ge (W*(X+Y+1))
  let cN := max 40960 N
  let c : ℝ := cN
  have c40960 : 40960 ≤ cN := le_max_left _ _
  have cpos : 0 < c := Nat.cast_pos.mpr ((by decide : 0 < 40960).trans_le c40960)
  have cLarge : W*(X+Y+1) ≤ c := hN.trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨A, hA, rearrange⟩ := comparison cpos hK ha₀ ha₁ hb₀ hb₁ hβ₀ hβ₁
  let U := (3*c)^(1/4:ℝ)
  have hU : 0 < U := by dsimp only [U]; positivity
  let B := 1+A+U
  have hB : 0 < B := by dsimp only [B]; linarith only [hA,hU]
  have uB : U ≤ B := by dsimp only [B]; linarith only [hA]
  have aB : A ≤ B := by dsimp only [B]; linarith only [hU]
  refine ⟨B,hB,?_⟩
  intro n p M L D hn hp hm length_total degree_total cube sampled
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have ppos : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have mpos : (0:ℝ) < M := Nat.cast_pos.mpr hm
  let ℓ : ℝ := (M:ℝ)/p
  let d : ℝ := (M:ℝ)/n
  let t := c*p/(ℓ*d^2)
  have lpos : 0 < ℓ := div_pos mpos ppos
  have dpos : 0 < d := div_pos mpos npos
  have tpos : 0 < t := div_pos (mul_pos cpos ppos) (mul_pos lpos (sq_pos_of_pos dpos))
  let h := (cN*n^2*p^2)/M^3+1
  have hpos : 0 < h := Nat.succ_pos _
  obtain ⟨cap, height⟩ := rounded_branch_window hn hp hm
    ((by decide : 2048 ≤ 40960).trans c40960) cube
  change (h:ℝ)+1 ≤ 3*t at cap
  change cN*n^2*p^2 ≤ (h+1)*M^3 at height
  let F := onlineRate α β (n:ℝ) (p:ℝ)
  have Fm : (n:ℝ) ≤ F := le_max_left _ _
  have Fp : 0 ≤ F := npos.le.trans Fm
  have leading : (n:ℝ)^α*(p:ℝ)^(2-2*α) ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have mixed : (n:ℝ)^(2-2*β)*(p:ℝ)^β ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have pairs : (p:ℝ) ≤ F := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  change (M:ℝ) ≤ B*F
  by_cases length_window : h*p ≤ M
  swap
  · have hout : ℓ ≤ 3*t := by
      have nat : M ≤ h*p := le_of_not_ge length_window
      have real : (M:ℝ) ≤ (h:ℝ)*p := by exact_mod_cast nat
      exact ((div_le_iff₀ ppos).mpr real).trans (by linarith only [cap])
    have m := mass_large_length_window mpos npos ppos cpos hout
    have branch : (n:ℝ)^(1/2:ℝ)*(p:ℝ)^(3/4:ℝ) ≤ F := by
      have h := (mixed_term_le βhi (show (3/4:ℝ) ≤ 1 by norm_num) npos ppos).trans (max_le mixed pairs)
      simpa only [show (2:ℝ)-2*(3/4)=1/2 by norm_num] using h
    exact (m.trans_eq (mul_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left branch hU.le).trans (mul_le_mul_of_nonneg_right uB Fp))
  by_cases degree_window : h*n ≤ M
  swap
  · have hout : d ≤ 3*t := by
      have nat : M ≤ h*n := le_of_not_ge degree_window
      have real : (M:ℝ) ≤ (h:ℝ)*n := by exact_mod_cast nat
      exact ((div_le_iff₀ npos).mpr real).trans (by linarith only [cap])
    have m := mass_large_degree_window mpos npos ppos cpos hout
    have branch := (square_root_rate_le npos ppos.le αhi).trans (max_le Fm leading)
    exact (m.trans_eq (mul_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left branch hU.le).trans (mul_le_mul_of_nonneg_right uB Fp))
  have hl : h ≤ L := Nat.le_of_mul_le_mul_left ((Nat.mul_comm p h).le.trans (length_window.trans length_total)) hp
  have hd : h ≤ D := Nat.le_of_mul_le_mul_left ((Nat.mul_comm n h).le.trans (degree_window.trans degree_total)) hn
  have Hsmall : 40960*n^2*p^2 ≤ (h+1)*M^3 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c40960)).trans height
  obtain ⟨Qn, count, sampled_bound⟩ := sampled h hpos hl hd length_window degree_window Hsmall
  let Q := (Qn:ℝ)/(p:ℝ)
  have hQ := branch_window_mean_lower (Q := Qn) hn hp height count
  change c*(ℓ^2*d^2) ≤ W*Q at hQ
  have qLower : (X+Y+1)*(ℓ^2*d^2) ≤ Q := by
    apply le_of_mul_le_mul_left (a := W) _ hpW
    calc
      _ = (W*(X+Y+1))*(ℓ^2*d^2) := by ring
      _ ≤ c*(ℓ^2*d^2) := mul_le_mul_of_nonneg_right cLarge (mul_nonneg (sq_nonneg ℓ) (sq_nonneg d))
      _ ≤ _ := hQ
  have cap' : (h:ℝ) ≤ 3*t := by linarith only [cap]
  have upperQ := sampled_bound.trans (upper lpos dpos (Nat.cast_nonneg h) tpos cap')
  let S := ℓ^(3/2:ℝ)*d^(3/2+(3-4*a)/(2-2*a))*t^((2*b+1)/(2*b)) +
    ℓ^(1/b)*d^2*t^((4*b-2*b^2-1)/b^2) + ℓ^(3/2:ℝ)*d^2*t^(5/4:ℝ)
  change Q ≤ (X+Y)*(ℓ^2*d^2)+K*S at upperQ
  have comparison : ℓ^2*d^2 ≤ K*S := by nlinarith only [qLower,upperQ]
  exact (rearrange mpos n1 ppos comparison).trans (mul_le_mul_of_nonneg_right aB Fp)

end OnlineReachabilityPreservers.Late
