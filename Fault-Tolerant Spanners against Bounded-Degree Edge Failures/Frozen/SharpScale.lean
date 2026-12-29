prelude
import SharpLaw
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n N b u m q W T k : Nat}

def floorDeg (k N : Nat) := max (8*(N.log2+1)+2) (max (2^14) ((5*2^k)^2))
def height (u : Nat) := 2^((20*u).log2+1)

theorem root (hu : floorDeg k N ≤ u) :
    2 ≤ speed u ∧ 5*2^k*speed u*speed u ≤ u ∧ 64*u ≤ speed u ^ 8 := by
  have hn : 2^14 ≤ u := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hu)
  have hhu : (5*2^k)^2 ≤ u := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hu)
  have hp : u ≠ 0 := by omega
  have hl : 14 ≤ u.log2 := (Nat.le_log2 hp).mpr hn
  have hq : speed u ^ 4 ≤ u := by
    rw [speed,← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
      (Nat.log2_self_le hp)
  refine ⟨Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [show 5*2^k*speed u*speed u = 5*2^k*(speed u)^2 by
      rw [Nat.pow_two];ac_rfl,Nat.mul_pow,← Nat.pow_mul]
    exact Nat.le_trans (Nat.mul_le_mul hhu hq) (Nat.le_of_eq (Nat.pow_two u).symm)
  · apply Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.le_of_lt Nat.lt_log2_self))
    rw [speed,← Nat.pow_mul,show 64=2^6 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem window (hn : n ≤ N) (hk : 3000 ≤ k) (hu : floorDeg k N ≤ u)
    (hp : 0 < b) (even : ∃ e, b=2*e) (lo : 16*b*u+1 ≤ n) (hi : n ≤ 20*b*u) :
    Regime n N b u (height u) (8*(N.log2+1)+2) (speed u) k := by
  obtain ⟨hq,hm,_⟩ := root hu
  have hd := Nat.le_trans (Nat.le_max_left _ _) hu
  unfold floorDeg at hd
  refine ⟨hp,even,lo,hi,hn,⟨_,rfl⟩,Nat.le_refl _,hd,Nat.le_of_lt Nat.lt_log2_self,?_,hk,hq,hm⟩
  rw [height,Nat.pow_succ]
  have := Nat.log2_self_le (show 20*u ≠ 0 by omega)
  omega

theorem choose (hn : n ≤ N) (hu : floorDeg K N ≤ u) (hs : 360*u ≤ n) :
    Regime n N (denom n u) u (height u) (8*(N.log2+1)+2) (speed u) K := by
  have hp : 0 < u := by
    have := Nat.le_trans (Nat.le_max_left _ _) hu
    unfold floorDeg at this
    omega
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
  refine window hn (Nat.le_refl _) hu (b := 2*e) (by omega) ⟨e,rfl⟩ ?_ ?_
  · rw [← Nat.mul_assoc,Nat.mul_assoc _ e,Nat.mul_comm e];omega
  · rw [← Nat.mul_assoc,Nat.mul_assoc _ e,Nat.mul_comm e];omega

structure Range (n N W T : Nat) : Prop where
  order : n ≤ N
  lower : 52*floorDeg K N ≤ W
  upper : 7*W ≤ n
  hops : n ≤ W^T

theorem Range.window (r : Range n N W T) :
    Regime n N (sampler n W) (W/52) (height (W/52)) (8*(N.log2+1)+2) (speed (W/52)) K ∧
    41*(W/52) ≤ W ∧ W ≤ 64*(W/52) ∧ 2*n^4 ≤ speed (W/52)^(40*T) := by
  have h := r.lower
  have hu : floorDeg K N ≤ W/52 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hh := r.upper
  have w := choose r.order hu (show 360*(W/52) ≤ n by omega)
  have ha := w.log
  have hb := w.degree
  have hw : W ≤ 64*(W/52) := by omega
  exact ⟨w,by omega,hw,time (by omega) (Nat.le_trans hw (root hu).2.2) r.hops⟩

theorem probability_scale (r : Range n N W T) :
    2*n ≤ W*sampler n W ∧ W*sampler n W ≤ 4*n := by
  obtain ⟨w,h₁,h₂,_⟩ := r.window
  have ht := Nat.mul_le_mul_right (sampler n W) h₁
  have hs := Nat.mul_le_mul_right (sampler n W) h₂
  rw [Nat.mul_assoc,Nat.mul_comm (W/52)] at ht hs
  have hx := w.high
  have hy := w.low
  rw [Nat.mul_assoc] at hx hy
  omega

theorem sparse_router (r : Range n N W T) :
    Lottery.safe (samples n (sampler n W)) (fun f =>
      (∀ x, W ≤ 16*load id (graph f) x ∧ load id (graph f) x ≤ W) ∧
      WalkMix.RoutesAll f W (40*T) 32) (N^6) := by
  obtain ⟨w,h₁,h₂,ht⟩ := r.window
  apply lift (lemma_B_1 w h₁ h₂ ht)
  rintro f ⟨h,ha⟩
  exact ⟨fun x => ⟨by have := (h x).1;omega,(h x).2⟩,ha⟩

theorem supply (r : Range n N W T) :
    Lottery.safe (samples n (sampler n W)) (WalkMix.Certificate W (40*T) 32) (N^6) := by
  obtain ⟨w,h₁,h₂,ht⟩ := r.window
  exact certificates w h₁ h₂ ht

variable {U F J : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
  {L C : Nat} {phys : F → U × U} {v : V n → U} {G : List F}
theorem theorem_5_4 (r : Range n N W T) (nd : G.Nodup)
    (inj : ∀ x y, v x = v y → x = y) (host : Host phys v G W L C) :
    (∃ out, Algorithm phys v G W L C out) ∧
    ∀ out, Algorithm phys v G W L C out →
      Lottery.safe ((samples n (sampler n W)).map out)
        (fun H => WalkMix.Quality phys v G H W L C (40*T) 32) (N^6) :=
  WalkMix.transfer (by have := r.window.1.low;omega) (supply r) nd inj host
end Sharp
