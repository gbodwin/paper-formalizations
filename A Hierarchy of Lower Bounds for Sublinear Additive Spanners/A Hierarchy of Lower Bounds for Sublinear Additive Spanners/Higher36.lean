import Stages36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {K R n i C I : ℕ}

theorem enough (hr : 100000 ≤ R) (hi : 3 ≤ i) :
    R ≤ R^i ∧ 2*R^i ≤ (R+4)^(i+1) := by
  constructor
  · exact Nat.le_self_pow (by omega) _
  rw [pow_succ']
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) i)

theorem room (hr : 100000 ≤ R) (_hi : 3 ≤ i) (a : 2*R*I ≤ (R+8)*R^i) :
    R^(i+1)+2*I ≤ (R+4)^(i+1) := by
  have x : 2*I ≤ 2*R^i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R by omega)
    linarith only [a,Nat.mul_le_mul_right (R^i) (show 8 ≤ R by omega)]
  rw [pow_succ',pow_succ' (R+4)]
  linarith only [x,Nat.mul_le_mul_left (R+4) (Nat.pow_le_pow_left (show R ≤ R+4 by omega) i),
    Nat.zero_le (R^i)]

theorem carry (hr : 100000 ≤ R) (hi : 3 ≤ i) (a : 2*R*I ≤ (R+8)*R^i) :
    2*R*(half (R^(i+1))+3*I) ≤ (R+8)*R^(i+1) := by
  have b : 2*half (R^(i+1)) ≤ R^(i+1)+1 := by unfold half;omega
  rw [pow_succ'] at b ⊢
  linarith only [Nat.mul_le_mul_left R b,a,(enough hr hi).1,
    Nat.mul_le_mul_right (R^i) hr,Nat.zero_le (R^i)]

def Cost (R i C : ℕ) :=
  5*R^2*C + R*R^i ≤ 10*i*R*R^i+80*i*R^i

theorem nextCost (a : 2*R*I ≤ (R+8)*R^i) (c : Cost R i C) :
    Cost R (i+1) (4*I+R*C) := by
  unfold Cost at *
  rw [pow_succ' R i]
  linarith only [Nat.mul_le_mul_left R a,Nat.mul_le_mul_left R c]

theorem shrink (hr : 100000 ≤ R) (hi : 100000*i ≤ R) (c : Cost R i C) :
    10*R*C + R^i ≤ 20*i*R^i := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R by omega)
  unfold Cost at c
  linarith only [c,Nat.mul_le_mul_right (R^i) (show 160*i ≤ R by omega)]

namespace Free
variable (T : Free G S K R)

theorem halfBlock (hr : 100000 ≤ R) (hi : 3 ≤ i) (hk : i ≤ K) :
    ∃ C I, Local G S (T.centers (i+1)) (half (R^i)) C I ∧
      Cost R i C ∧ 2*R*I ≤ (R+8)*R^i := by
  induction i,hi using Nat.le_induction with
  | base =>
    obtain ⟨c,f,a⟩ := T.third hk hr le_rfl (by unfold half; omega)
    have b : 2*half (R^3) ≤ R^3+1 := by unfold half;omega
    have t := Nat.mul_le_mul_right (R^2) hr
    refine ⟨_,_,f.localize,?_,?_⟩
    · unfold Cost
      linarith only [Nat.mul_le_mul_left R a,Nat.mul_le_mul_left R b,
        Nat.mul_le_mul_right (R^3) hr,(enough hr (le_refl 3)).1,Nat.zero_le (R^3)]
    · linarith only [Nat.mul_le_mul_left R b,t,(enough hr (show 3 ≤ 3 by decide)).1,
        Nat.mul_le_mul_right R hr,hr]
  | succ i hi ih =>
    obtain ⟨C,I,l,c,a⟩ := ih (by omega)
    have b : half (R^(i+1)) ≤ 0+R*half (R^i) := by
      have g := Nat.mul_le_mul_left R (show R^i ≤ 2*half (R^i) by unfold half;omega)
      rw [Nat.mul_left_comm] at g
      rw [pow_succ']
      unfold half at *
      omega
    have u := room hr hi a
    have v : half (R^(i+1))+2*I ≤ (R+4)^(i+1) := by unfold half;omega
    have f := T.sweep (by omega : 2 ≤ i+1) hk empty l le_rfl b v
    rw [max_eq_right (Nat.zero_le _)] at f
    exact ⟨_,_,f.localize,nextCost a c,carry hr hi a⟩
end Free
end Uniform36
