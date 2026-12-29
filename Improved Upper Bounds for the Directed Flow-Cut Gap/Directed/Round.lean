import Directed.Long
namespace Directed.Witness
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n h m D : ℕ} {L A ρ : K}

theorem balance (hh : 0 < h) (hn : h ≤ n) (hn' : (n:K) ≤ (h:K)^3) :
    ∃ r : ℕ, 0 < r ∧ r ≤ h ∧ (n:K)*(r:K)^2 ≤ 4*(h:K)^3 ∧ (h:K)^3 ≤ n*(r:K)^2 := by
  have h0 : (0:K) < h := by positivity
  have he : ∃ r : ℕ, (h:K)^3 ≤ n*(r:K)^2 :=
    ⟨h,by rw [show (3:ℕ) = 2+1 from rfl,pow_succ']; gcongr⟩
  let r := Nat.find he
  have hr : (h:K)^3 ≤ n*(r:K)^2 := Nat.find_spec he
  have hp : 0 < r := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hr
    exact (show 0 < (h:K)^3 by positivity).not_ge hr
  refine ⟨r,hp,Nat.find_min' he ?_,?_,hr⟩
  · rw [show (3:ℕ)=2+1 from rfl,pow_succ']
    gcongr
  by_cases e : r = 1
  · rw [e,Nat.cast_one,one_pow,mul_one]
    linarith [show 0 < (h:K)^3 by positivity]
  have hmin := lt_of_not_ge (Nat.find_min he (show r-1 < r by omega))
  have hle : (r:K) ≤ 2*((r-1:ℕ):K) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  calc
    _ ≤ (n:K)*(2*((r-1:ℕ):K))^2 := by gcongr
    _ ≤ _ := by linarith only [hmin]

variable [FloorSemiring K]

theorem dimensions (ha : 1 ≤ A) (hl : 1 ≤ L) (hn : L ≤ (n:K))
    (big : (n:K)*(32*A)^3 < L^3) :
    ∃ h : ℕ, 0 < h ∧ h ≤ n ∧ (n:K) ≤ (h:K)^3 ∧ L ≤ 32*A*h ∧
      A*(1/L)+1/L ≤ 1/4 ∧ (3:K)*h*(A*(1/L)+1/L) ≤ 1/2 := by
  have ha' := zero_lt_one.trans_le ha
  have hl' := zero_lt_one.trans_le hl
  have hL : 32*A ≤ L := by
    by_contra! hh
    exact big.not_ge ((pow_le_pow_left₀ hl'.le hh.le _).trans
      (le_mul_of_one_le_left (by positivity) (hl.trans hn)))
  let h := ⌊L/(16*A)⌋₊
  have hp : 0 < h := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr (by linarith))
  have hu : (h:K)*(16*A) ≤ L :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hd : L < ((h:K)+1)*(16*A) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hd' : L ≤ 32*A*h := by linarith
  refine ⟨h,hp,Nat.cast_le (α := K) |>.mp ?_,?_,hd',?_,?_⟩
  · exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 16*A)).trans (hu.trans hn)
  · apply le_of_mul_le_mul_right _ (show 0 < (32*A)^3 by positivity)
    have ht := pow_le_pow_left₀ hl'.le hd' 3
    rw [mul_pow] at ht
    linarith only [big,ht]
  · field_simp
    linarith
  · field_simp
    linarith only [hu,mul_le_mul_of_nonneg_left ha (show (0:K) ≤ h by positivity)]
end Directed.Witness
