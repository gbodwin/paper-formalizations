import Unlayered.Stripes
namespace Unlayered.Pairwise.Param
open Grid InnerGrid Inner Base
noncomputable section
variable (P : Param)

theorem huge : 4294967296*(P.c : ℤ)^5 ≤ P.r := by
  have hc : 16 ≤ (P.c : ℤ) := by exact_mod_cast P.large
  have ha : 4294967296 ≤ (P.c : ℤ)^8 := by
    exact pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 16) hc 8
  rw [r,Nat.cast_pow]
  calc
    _ ≤ (P.c : ℤ)^8 * (P.c : ℤ)^5 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by omega) (by decide)

theorem L_eq : (P.L : ℤ) = 1073741824*(P.c : ℤ)^3 * P.t := by
  unfold L m
  push_cast
  ring

theorem amount (a : P.Idx) :
    (P.L : ℝ) ≤ len P.hi a ∧ (len P.hi a : ℝ) ≤ (P.L : ℝ)+P.t := by
  have hd := P.displacement a
  obtain ⟨hx,hx',_⟩ := P.hi.shape _ a.2.property
  have hp : 0 < a.2.val.1 := by have := P.rp; omega
  have h₁ : (P.L : ℤ) ≤ len P.hi a := Int.le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg P.L)).trans hd.ge) hp
  have h₂ : (len P.hi a : ℤ) ≤ (P.L : ℤ) + P.t := by
    have hm : a.2.val ∈ (W P.c : Set Vec) := a.2.property
    rw [exact_set] at hm
    obtain ⟨i,hi,he⟩ := hm
    have hxi : (P.r : ℤ) - P.c ≤ a.2.val.1 := by
      rw [he,r,Nat.cast_pow]; simp only [X]; have := hi.1; omega
    have hpow : (P.c : ℤ)^4 ≤ (P.c : ℤ)^5 :=
      pow_le_pow_right₀ (by have := P.cp; omega) (by decide)
    have h₃ : (P.L : ℤ)*P.c ≤ P.t*a.2.val.1 := by
      have hhh : 1073741824*(P.c : ℤ)^4 ≤ a.2.val.1 := by linarith [P.huge]
      rw [P.L_eq]
      linarith only [mul_le_mul_of_nonneg_left hhh (Int.natCast_nonneg P.t)]
    apply Int.le_of_mul_le_mul_right _ hp
    linarith only [hd,h₃,mul_le_mul_of_nonneg_left hxi (Int.natCast_nonneg P.L)]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem index_exists (a : P.Idx) :
    ∃ i, Valid P.c i ∧ a.2.val = (X P.r P.c i,Y P.c i) := by
  have hh : a.2.val ∈ (W P.c : Set Vec) := a.2.property
  rw [exact_set] at hh
  simp only [r,Nat.cast_pow]
  exact hh

def tag (a : P.Idx) := (P.index_exists a).choose
theorem valid (a : P.Idx) : Valid P.c (P.tag a) := (P.index_exists a).choose_spec.1
theorem components (a : P.Idx) :
    a.2.val = (X P.r P.c (P.tag a),Y P.c (P.tag a)) := (P.index_exists a).choose_spec.2

def innerF (a : P.Idx) : Functional (W P.c) a.2.val where
  A := 2*P.tag a-1
  B := 2
  support := by
    have hr : 2*(P.c : ℤ) ≤ (P.c : ℤ)^102 := by
      linarith [radius (show 2 ≤ (P.c : ℤ) by have := P.large; omega),sq_nonneg (P.c : ℤ)]
    rw [P.components a, exact_set,r,Nat.cast_pow]
    exact innerExposes hr (P.valid a)

theorem denom (a : P.Idx) : (P.r : ℤ) ≤ 2*(P.innerF a).form a.2.val := by
  have hs := P.hi.shape _ a.2.property
  have h₁ : 0 ≤ a.2.val.1 := by omega
  have h₂ := (P.valid a).1
  have hm := mul_nonneg (show 0 ≤ 2*P.tag a-2 by omega) h₁
  change _ ≤ 2*((2*P.tag a-1)*a.2.val.1+2*a.2.val.2)
  linarith only [hm,hs.1,hs.2.2.1]

theorem drop_bound (a b : P.Idx) :
    (P.innerF a).form a.2.val - (P.innerF a).form b.2.val ≤ (P.c : ℤ)^2 := by
  have hi := P.valid a
  have hj := P.valid b
  have he : (P.innerF a).form a.2.val - (P.innerF a).form b.2.val = (P.tag b-P.tag a)^2 := by
    change ((2*P.tag a-1)*a.2.val.1+2*a.2.val.2) -
      ((2*P.tag a-1)*b.2.val.1+2*b.2.val.2) = _
    rw [P.components a,P.components b]
    simp only [X]
    linarith only [parabola P.c (P.tag a) (P.tag b)]
  rw [he]
  unfold Valid at *
  nlinarith [mul_nonneg (show 0 ≤ (P.c : ℤ) - (P.tag b-P.tag a) by omega)
    (show 0 ≤ (P.c : ℤ) + (P.tag b-P.tag a) by omega)]

def cost (a b : P.Idx) := (len P.hi b : ℝ) * (P.innerF a).score b.2.val

theorem cost_bounds (a b : P.Idx) :
    (P.L : ℝ)-P.t ≤ P.cost a b ∧ P.cost a b ≤ (P.L : ℝ)+P.t := by
  have ha := P.amount b
  have hs := ((P.innerF a).strict b.2.property).2.1
  have hsize : (P.L : ℤ) * ((P.innerF a).form a.2.val - (P.innerF a).form b.2.val)
      ≤ (P.t : ℤ) * (P.innerF a).form a.2.val := by
    apply (mul_le_mul_of_nonneg_left (P.drop_bound a b) (Int.natCast_nonneg P.L)).trans
    have hh : 1073741824*(P.c : ℤ)^5 ≤ (P.innerF a).form a.2.val := by
      linarith [P.huge,P.denom a,Int.natCast_nonneg P.r]
    rw [P.L_eq]
    linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg P.t)]
  have hreal : (P.L : ℝ)*(((P.innerF a).form a.2.val : ℝ) - (P.innerF a).form b.2.val)
      ≤ (P.t : ℝ)*(P.innerF a).form a.2.val := by exact_mod_cast hsize
  have hl : (P.L : ℝ)-P.t ≤ (P.L : ℝ) * (P.innerF a).score b.2.val := by
    unfold Functional.score
    rw [← mul_div_assoc, le_div_iff₀ (P.innerF a).pos]
    linarith only [hreal]
  have hlt : (P.t : ℝ) ≤ P.L := by
    have h₁ : P.t ≤ P.m := by
      unfold m
      exact Nat.le_mul_of_pos_left _ (by have := P.cp; positivity)
    exact_mod_cast h₁.trans (Nat.le_mul_of_pos_left _ P.cp)
  have hn : 0 ≤ (P.innerF a).score b.2.val := by
    have hL : 0 < (P.L : ℝ) := by exact_mod_cast P.lp
    exact nonneg_of_mul_nonneg_right (by linarith only [hlt,hl] :
      0 ≤ (P.L : ℝ) * (P.innerF a).score b.2.val) hL
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right ha.1 hn),
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hs).trans ha.2⟩
end
end Unlayered.Pairwise.Param
