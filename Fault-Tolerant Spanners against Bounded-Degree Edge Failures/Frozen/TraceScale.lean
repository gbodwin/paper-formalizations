prelude
import TraceLaw
namespace TraceBound
open LocalGraph
variable {n N b u m q W t : Nat}

def order (N : Nat) := 2^((8*(N.log2+1)+2).log2+1)
def threshold (N : Nat) := (20*(1+2*order N))^2
def speed (u : Nat) := 2^(u.log2/4)
def denom (n u : Nat) := 2*(n/(36*u))

theorem order_bounds (N : Nat) :
    8*(N.log2+1)+2 ≤ order N ∧ order N ≤ 2*(8*(N.log2+1)+2) := by
  refine ⟨Nat.le_of_lt Nat.lt_log2_self,?_⟩
  rw [order,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem root (hu : threshold N ≤ u) :
    2 ≤ speed u ∧ 20*speed u*speed u*(1+2*order N) ≤ u ∧ 64*u ≤ speed u ^ 8 := by
  have hm := (order_bounds N).1
  have hn : 2^14 ≤ u := Nat.le_trans (Nat.pow_le_pow_left
    (show 128 ≤ 20*(1+2*order N) by omega) 2) hu
  have hp : u ≠ 0 := by omega
  have hl : 14 ≤ u.log2 := (Nat.le_log2 hp).mpr hn
  have hq : speed u ^ 4 ≤ u := by
    rw [speed,← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
      (Nat.log2_self_le hp)
  refine ⟨Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [show 20*speed u*speed u*(1+2*order N) = 20*(1+2*order N)*(speed u)^2 by
      rw [Nat.pow_two];ac_rfl,Nat.mul_pow,← Nat.pow_mul]
    exact Nat.le_trans (Nat.mul_le_mul hu hq) (Nat.le_of_eq (Nat.pow_two u).symm)
  · apply Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.le_of_lt Nat.lt_log2_self))
    rw [speed,← Nat.pow_mul,show 64=2^6 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem time (hn : 2 ≤ n) (speedUp : W ≤ q^8) (h : n ≤ W^t) :
    2*n^4 ≤ q^(40*t) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ hn)
  have ht := Nat.le_trans h (Nat.pow_le_pow_left speedUp t)
  rw [Nat.mul_comm n,← Nat.pow_succ]
  apply Nat.le_trans (Nat.pow_le_pow_left ht _)
  rw [← Nat.pow_mul,← Nat.pow_mul,show 8*(t*Nat.succ 4) = 40*t by omega];exact Nat.le_refl _

theorem choose (hn : n ≤ N) (hu : threshold N ≤ u) (hs : 360*u ≤ n) :
    Window n N (denom n u) u (order N) (speed u) := by
  obtain ⟨hq,hm,_⟩ := root hu
  have hp : 0 < u := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 20*(1+2*order N))) hu
  have hp' : 0 < 36*u := by omega
  let e := n/(36*u)
  have he : 10 ≤ e := (Nat.le_div_iff_mul_le hp').mpr (by omega)
  have hl := Nat.div_mul_le_self n (36*u)
  have hh := Nat.lt_mul_div_succ n hp'
  change e * (36*u) ≤ n at hl
  change n < 36*u*(e+1) at hh
  rw [Nat.mul_comm e,Nat.mul_assoc] at hl
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at hh
  have h' := Nat.mul_le_mul_left u he
  change Window n N (2*e) u _ _
  refine ⟨by omega,⟨e,rfl⟩,?_,?_,hn,⟨_,rfl⟩,(order_bounds N).1,hq,hm⟩
  · rw [← Nat.mul_assoc,Nat.mul_assoc _ e,Nat.mul_comm e];omega
  · rw [← Nat.mul_assoc,Nat.mul_assoc _ e,Nat.mul_comm e];omega
end TraceBound
