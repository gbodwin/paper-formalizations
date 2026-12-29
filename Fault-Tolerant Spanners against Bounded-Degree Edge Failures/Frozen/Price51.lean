prelude
import Balls51
namespace Prose51
open JointCover Coordinate Event38 Duo47 Select49
variable {u x N t D B W f q : Nat}
def span (D u : Nat) := u^20*(D*u)
def cap (N B D : Nat) := max (400*LocalGraph.bits N)
  ((3*L N)*(B*span D (L N)+span D (L N)))
def toll (N B D : Nat) :=
  46080*B*(3*L N)*cap N B D*cost N (2*(3*L N))
def threshold (N B D : Nat) :=
  36 + (L N)^2 + B + 216*Sharp.floorDeg Sharp.K N + toll N B D

theorem terms (N B D : Nat) :
    let P := threshold N B D
    36≤P ∧ (L N)^2≤P ∧ B≤P ∧ 216*Sharp.floorDeg Sharp.K N≤P ∧ toll N B D≤P :=
  by unfold threshold;omega

theorem spanMono (e : u ≤ t) : span D u ≤ span D t :=
  Nat.mul_le_mul (Nat.pow_le_pow_left e _) (Nat.mul_le_mul_left _ e)
theorem costMono (e : u≤t) : cost N (2*(3*u)) ≤ cost N (2*(3*t)) := by
  unfold cost WalkMix.costLimit WalkMix.allowance
  omega

theorem price (hn : 0<N) (pw : 0<W) (top : W≤N*N) (ul : u ≤ L N) :
    fee N W B (span D u) ≤ cap N B D := by
  have top' : N*W < 2^(3*L N) := by
    rw [Nat.mul_comm 3,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ top)
    rw [←Nat.mul_assoc,←Nat.pow_two,←Nat.pow_succ]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have g : (N*W).log2+1 ≤ 3*L N :=
    (Nat.log2_lt (Nat.ne_of_gt (Nat.mul_pos hn pw))).mpr top'
  unfold fee cap bill
  simp only [Nat.one_mul]
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans (Nat.mul_le_mul g
    (Nat.add_le_add (Nat.mul_le_mul_left _ (spanMono ul)) (spanMono ul))) (Nat.le_max_right _ _)⟩

theorem gate (z : Scale N t (threshold N B D) u x)
    (hn : 0<N) (pw : 0<W) (top : W≤N*N) :
    96*(B*60)*(3*u*(x+1)^3)*fee N W B (span D u)*cost N (2*(3*u))≤x^5 := by
  have lx := z.large
  have hi : (x+1)^3≤8*x^3 := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (show x+1≤2*x by omega) 3
  have dl : u ≤ L N := z.digits hn
  calc
    _ ≤ 96*(B*60)*(3*L N*(8*x^3))*cap N B D*cost N (2*(3*L N)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ dl) hi)) (price hn pw top dl)) (costMono dl)
    _ = toll N B D*x^3 := by unfold toll;rw [show 46080=96*60*8 by decide];ac_rfl
    _ ≤ x*x^3 := Nat.mul_le_mul_right _ (Nat.le_trans (terms N B D).2.2.2.2 z.big)
    _ = x^4 := by rw [Nat.pow_succ x 3,Nat.mul_comm]
    _ ≤ x^5 := Nat.pow_le_pow_right (by omega) (by decide)

theorem weight (z : Scale N t (threshold N B D) u x) (pb : 0<B)
    (pf : 1≤f) (fn : f≤N) (lw : f*x^10≤W) (up : W≤f*(x+1)^10) :
    0<W ∧ W≤N*N ∧ 36≤floorLoad W B ∧
    216*Sharp.floorDeg Sharp.K N ≤ floorLoad W B ∧ N≤(floorLoad W B)^(3*u) := by
  have d := z.large
  have h := z.two
  obtain ⟨a,_,b,c,_⟩ := terms N B D
  have w := Nat.le_trans (Nat.le_mul_of_pos_left (x^10) pf) lw
  have m : x^9 ≤ floorLoad W B := by
    apply Nat.le_of_mul_le_mul_left _ pb
    apply Nat.le_trans _ (Nat.le_trans w (floor_ok pb))
    rw [Nat.pow_succ x 9,Nat.mul_comm _ x]
    exact Nat.mul_le_mul_right _ (Nat.le_trans b z.big)
  have p := Nat.le_trans z.big (Nat.le_trans (Nat.le_self_pow (by decide : 9≠0) _) m)
  have top : (x+1)^10 ≤ N := by
    have g : x+1 ≤ x^2 := by
      have := Nat.mul_le_mul_right x (show 2≤x by omega)
      rw [Nat.pow_two];omega
    apply Nat.le_trans (Nat.pow_le_pow_left g _) 
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) z.low
  refine ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) w,Nat.le_trans up (Nat.mul_le_mul fn top),
    Nat.le_trans a p,Nat.le_trans c p,?_⟩
  apply Nat.le_trans z.raised
  apply Nat.le_trans _ (Nat.pow_le_pow_left m _)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)
end Prose51
