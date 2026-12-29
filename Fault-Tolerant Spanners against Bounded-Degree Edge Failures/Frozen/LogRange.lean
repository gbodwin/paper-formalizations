prelude
import ThinFamily
namespace TraceBound
open JointCover LocalGraph
variable {n N W T : Nat}

def base (N W : Nat) := W/52/(20*(1+2*order N))
structure LogRange (n N W T : Nat) : Prop where
  order : n ≤ N
  lower : 4 ≤ base N W
  upper : 7*W ≤ n
  hops : n ≤ base N W ^ T

theorem LogRange.setup (r : LogRange n N W T) :
    ∃ q, Window n N (sampler n W) (W/52) (TraceBound.order N) q ∧
      41*(W/52) ≤ W ∧ W ≤ 64*(W/52) ∧ 2*n^4 ≤ q^(20*T) := by
  let a := base N W
  let q := 2^(a.log2/2)
  have ha : 4 ≤ a := r.lower
  have hx : 2 ≤ a.log2 := (Nat.le_log2 (by omega : a ≠ 0)).mpr ha
  have hq : 2 ≤ q := Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ : q*q ≤ a := by
    unfold q
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (by omega))
  have h₂ : a ≤ q^4 := by
    unfold q; rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by omega))
  have mix : 20*q*q*(1+2*TraceBound.order N) ≤ W/52 := by
    rw [show 20*q*q*(1+2*TraceBound.order N)=q*q*(20*(1+2*TraceBound.order N)) by ac_rfl]
    exact (Nat.le_div_iff_mul_le (by omega)).mp h₁
  have hu : 10 ≤ W/52 := by
    have := Nat.mul_le_mul_right (1+2*TraceBound.order N)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hq) hq)
    omega
  have hd : 360*(W/52) ≤ n := by have := r.upper;omega
  have hp' : 0 < 36*(W/52) := by omega
  let e := n/(36*(W/52))
  have he : 10 ≤ e := (Nat.le_div_iff_mul_le hp').mpr (by omega)
  have hl := Nat.div_mul_le_self n (36*(W/52))
  have hh := Nat.lt_mul_div_succ n hp'
  change e * (36*(W/52)) ≤ n at hl
  change n < 36*(W/52)*(e+1) at hh
  rw [Nat.mul_comm e,Nat.mul_assoc] at hl
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at hh
  have h' := Nat.mul_le_mul_left (W/52) he
  refine ⟨q,⟨show 0 < 2*e by omega,⟨e,rfl⟩,?_,?_,r.order,⟨_,rfl⟩,(order_bounds N).1,hq,mix⟩,
    by omega,by omega,?_⟩
  · change 16*(2*e)*(W/52)+1 ≤ n
    rw [← Nat.mul_assoc,Nat.mul_assoc _ e,Nat.mul_comm e];omega
  · change n ≤ 20*(2*e)*(W/52)
    rw [← Nat.mul_assoc,Nat.mul_assoc _ e,Nat.mul_comm e];omega
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ n))
    rw [Nat.mul_comm n,← Nat.pow_succ]
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans r.hops (Nat.pow_le_pow_left h₂ T)) _)
    rw [← Nat.pow_mul,← Nat.pow_mul,show 4*(T*Nat.succ 4)=20*T by omega];exact Nat.le_refl _

theorem log_router (r : LogRange n N W T) :
    Lottery.safe (samples n (sampler n W)) (fun f =>
      (∀ x, 4*(W/52) ≤ load id (graph f) x ∧ load id (graph f) x ≤ W) ∧
      WalkMix.RoutesAll f W (20*T) 32) (N^6) := by
  obtain ⟨q,w,h₁,h₂,ht⟩ := r.setup
  exact lemma_B_1 w h₁ h₂ ht
theorem log_supply (r : LogRange n N W T) :
    Lottery.safe (samples n (sampler n W)) (WalkMix.Certificate W (20*T) 32) (N^6) := by
  obtain ⟨q,w,h₁,h₂,ht⟩ := r.setup
  exact certificates w h₁ h₂ ht
end TraceBound
