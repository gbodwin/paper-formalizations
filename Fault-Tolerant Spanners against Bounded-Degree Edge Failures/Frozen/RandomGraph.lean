prelude
import RationalScale
namespace PairLaw
open LocalGraph JointCover WalkMix TraceBound Fabric
variable {n N P Q T : Nat}

def UnitRouter (f : State n) (T : Nat) :=
  ∀ (A : Type) [DecidableEq A] (virt : A → V n × V n) (ds : List A), ds.Nodup →
    (∀ t : Bool, ∀ x, mass ds (fun a => hit x (if t then (virt a).2 else (virt a).1)) ≤ load id (graph f) x) →
    ∃ p, Embeds virt id ds (graph f) (40*T+40*T) (costLimit n (40*T) 64) p

def Success (P Q T : Nat) (f : State n) :=
  (∀ x, n*P ≤ 10*load id (graph f) x*Q ∧ load id (graph f) x*Q ≤ 6*(n*P)) ∧
    UnitRouter f T

theorem lemma_B_1 (hp : 0 < P) (hq : P ≤ Q) (hn : n ≤ N)
    (hd : 36*Q*Sharp.floorDeg Sharp.K N ≤ n*P) (ht : n*Q^T ≤ (n*P)^T) :
    Lottery.safe (ER n P Q) (Success P Q T) (N^5) := by
  obtain ⟨b,s⟩ := choose hp hq
  obtain ⟨u,w,lo,hi,sp⟩ := calibrate s hn (Nat.le_refl _) hd
  have hn' : 2 ≤ n := by
    have hu : 1 ≤ u := by have := w.degree;omega
    have := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 s.bp) hu) (Nat.le_of_lt w.low)
    omega
  apply combine s (Nat.le_trans hn' hn) (Sharp.law w (Nat.le_refl _) (by omega : 41*u ≤ 64*u))
  rintro f g ⟨B,r,sc,c⟩ ⟨_,rg,_⟩
  have hr := combine_route (by omega) g r sc (many (reach_all r sc c (steps s hn' ht hi sp)))
  have bounds (x : V n) :
      4*u ≤ load id (graph (merged f g)) x ∧ load id (graph (merged f g)) x ≤ 2*(41*u) := by
    rw [valence]
    obtain ⟨a,d⟩ := degrees f g x
    exact ⟨Nat.le_trans (r.low _) a,Nat.le_trans d
      (by have := r.high x;have := rg.high x;omega)⟩
  constructor
  · intro x
    obtain ⟨a,d⟩ := bounds x
    change n*P ≤ 10*load id (graph (merged f g)) x*Q ∧ load id (graph (merged f g)) x*Q ≤ 6*(n*P)
    refine ⟨Nat.le_trans hi (Nat.mul_le_mul_right _ (by omega)),?_⟩
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ lo)
    rw [← Nat.mul_assoc 6]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro A i virt ds nd h
    exact hr A virt ds nd (fun t x => Nat.le_trans (h t x) (bounds x).2)
end PairLaw
