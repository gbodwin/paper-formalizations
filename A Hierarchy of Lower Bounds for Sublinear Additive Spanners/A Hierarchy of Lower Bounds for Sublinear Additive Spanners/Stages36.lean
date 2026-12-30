import Sweep36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {K R n p c : ℕ}

def half (x : ℕ) := (x+1)/2

theorem roundUp {d m : ℕ} (h : 0 < m) :
    ∃ q, d ≤ q*m ∧ q*m ≤ d+m := by
  refine ⟨d/m+1,?_,?_⟩
  · rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ d h).le
  rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

namespace Free
variable (T : Free G S K R)

theorem second (hk : 3 ≤ K) (hr : 100000 ≤ R)
    (l : p ≤ R^2) (a : 48*p ≤ (c-23)^2) (b : 23 ≤ c) (u : c ≤ 12*R) :
    Local G S (T.centers 3) p c (p+10*R) := by
  intro x y m w h
  rcases T.square (by omega) hr w (by omega) ((Nat.mul_le_mul_left _ h).trans a)
    (by omega) with r|⟨s,t⟩
  · exact Or.inl (r.weaken (by omega))
  exact Or.inr ⟨s.more (by omega),t.more (by omega)⟩

theorem firstStage (hk : 3 ≤ K) (hr : 100000 ≤ R) :
    Flex G S (T.centers 4) ((R^3+15)/16) (2*R^2) (3*(R^2+10*R)) := by
  let p := (R^2+3)/4
  let c := (7*R+1)/2
  let q := (R+3)/4
  have r := Nat.mul_le_mul_right R hr
  have g : R^2 ≤ 4*p ∧ 4*p ≤ R^2+3 := by unfold p;omega
  have s : R ≤ 4*q ∧ 4*q ≤ R+3 := by unfold q;omega
  have t : 7*R ≤ 2*c ∧ 2*c ≤ 7*R+1 := by unfold c;omega
  have e : 48*p ≤ (c-23)^2 := by
    nlinarith only [Nat.pow_le_pow_left (show 7*R ≤ 2*(c-23)+46 by omega) 2,
      g.2,t.2,r,hr,Nat.sub_le c 23]
  have l := T.second hk hr (by omega : p ≤ R^2) e (by omega) (by omega)
  have b : (R^3+15)/16 ≤ 0+q*p := by
    have : R^3 ≤ 16*(q*p) := by linarith only [Nat.mul_le_mul s.1 g.1]
    omega
  have a : (R^3+15)/16+2*(p+10*R) ≤ (R+4)^3 := by
    have : (R^3+15)/16 ≤ R^3 := by omega
    nlinarith only [this,g.2,hr,Nat.zero_le (R^2)]
  apply (T.sweep (by decide : 2 ≤ 3) hk empty l (by omega) b a).relax
  rw [max_eq_right (Nat.zero_le _)]
  linarith only [g.2,Nat.mul_le_mul s.2 t.2,r,hr]

theorem secondStage (hk : 3 ≤ K) (hr : 100000 ≤ R) :
    Flex G S (T.centers 4) ((R^3+3)/4) (4*R^2) (3*(R^2+10*R)) := by
  let p := half (R^2)
  let q := (3*R+7)/8
  have r := Nat.mul_le_mul_right R hr
  have g : R^2 ≤ 2*p ∧ 2*p ≤ R^2+1 := by unfold p half;omega
  have s : 3*R ≤ 8*q ∧ 8*q ≤ 3*R+7 := by unfold q;omega
  have e : 48*p ≤ (5*R-23)^2 := by
    nlinarith only [Nat.pow_le_pow_left (show 5*R ≤ (5*R-23)+23 by omega) 2,
      g.2,r,hr,Nat.sub_le (5*R) 23]
  have l := T.second hk hr (by omega : p ≤ R^2) e (by omega) (by omega)
  have b : (R^3+3)/4 ≤ (R^3+15)/16+q*p := by
    have : 3*R^3 ≤ 16*(q*p) := by linarith only [Nat.mul_le_mul s.1 g.1]
    omega
  have a : (R^3+3)/4+2*(p+10*R) ≤ (R+4)^3 := by
    have : (R^3+3)/4 ≤ R^3 := by omega
    nlinarith only [this,g.2,hr,Nat.zero_le (R^2)]
  apply (T.sweep (by decide : 2 ≤ 3) hk (T.firstStage hk hr) l (by omega) b a).relax
  rw [max_eq_right (show 2*R^2 ≤ 4*(p+10*R) by omega)]
  linarith only [g.2,Nat.mul_le_mul_right R s.2,r,hr]

theorem third (hk : 3 ≤ K) (hr : 100000 ≤ R) (lo : half (R^3) ≤ n) (hi : n ≤ R^3) :
    ∃ C, Flex G S (T.centers 4) n C (3*(R^2+10*R)) ∧ 10*R*C ≤ 70*n+23*R^3 := by
  have r := Nat.mul_le_mul_right R hr
  have e : 48*R^2 ≤ (7*R-23)^2 := by
    nlinarith only [Nat.pow_le_pow_left (show 7*R ≤ (7*R-23)+23 by omega) 2,
      r,hr,Nat.sub_le (7*R) 23]
  have l := T.second hk hr le_rfl e (by omega) (by omega)
  obtain ⟨q,b,t⟩ := roundUp (d := n-(R^3+3)/4) (by positivity : 0 < R^2)
  unfold half at lo
  have a : n+2*(R^2+10*R) ≤ (R+4)^3 := by nlinarith
  refine ⟨_,T.sweep (by decide : 2 ≤ 3) hk (T.secondStage hk hr) l (by omega)
    (by omega : n ≤ (R^3+3)/4+q*R^2) a,?_⟩
  rw [max_eq_right (show 4*R^2 ≤ 4*(R^2+10*R) by omega)]
  have : 4*(q*R^2)+R^3 ≤ 4*n+4*R^2 := by omega
  linarith only [this,Nat.mul_le_mul_right (R^2) hr,Nat.zero_le (R^2)]
end Free
end Uniform36
