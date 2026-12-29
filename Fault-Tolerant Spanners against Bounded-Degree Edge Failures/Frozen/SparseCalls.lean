prelude
import TraceScale
namespace TraceBound
open LocalGraph JointCover
variable {n N W T : Nat}

def sampler (n W : Nat) := denom n (W/52)
structure Range (n N W T : Nat) : Prop where
  order : n ≤ N
  lower : 52*threshold N ≤ W
  upper : 7*W ≤ n
  hops : n ≤ W^T

theorem Range.window (r : Range n N W T) :
    Window n N (sampler n W) (W/52) (TraceBound.order N) (speed (W/52)) ∧
    41*(W/52) ≤ W ∧ W ≤ 64*(W/52) ∧ 2*n^4 ≤ speed (W/52)^(40*T) := by
  have h := r.lower
  have hu : threshold N ≤ W/52 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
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
end TraceBound
