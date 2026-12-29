prelude
import Tagged52
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51
variable {u t x N D Q W f : Nat}
def limit (N u x : Nat) := min N (3*u*(x+1)^7)
def rho (N D : Nat) := (20*L N+1)*(20*L N+1)*(3*L N)*2*span D (L N)

theorem one (pw : 0<W) : floorLoad W 1 = W := by unfold floorLoad;rw [Nat.div_one];omega

theorem length (pu : 2≤u) (D : Nat) :
    2*Host.span (D*u) (20*u) ≤ span D u := by
  have a : 80*u ≤ u^20 := by
    have e : 80 ≤ u^19 := Nat.le_trans (by decide : 80≤2^19) (Nat.pow_le_pow_left pu _)
    rw [Nat.pow_succ u 19]
    exact Nat.mul_le_mul_right _ e
  apply Nat.le_trans _ (Nat.mul_le_mul_right (D*u) a)
  unfold Host.span
  rw [←Nat.add_mul,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem room (pu : 2≤u) (hn : 0<N) (pw : 0<W) (D : Nat) :
    4*L N*Host.span (D*u) (20*u)≤fee N W 1 (span D u) := by
  have e : N≤N*(1*W) := Nat.le_mul_of_pos_right _ (by simpa)
  have b : L N ≤ (N*(1*W)).log2+1 :=
    Nat.succ_le_succ ((Nat.le_log2 (by omega : N*(1*W)≠0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) e))
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  unfold bill
  rw [Nat.one_mul 1,Nat.one_mul (span D u),←Nat.two_mul]
  apply Nat.le_trans _ (Nat.mul_le_mul b (Nat.mul_le_mul_left 2 (length pu D)))
  apply Nat.le_of_eq;rw [show 4=2*2 by decide];ac_rfl

theorem rounds (qn : Q≤N) (wn : W≤N*N) :
    N*(Q*W)<2^(4*L N) := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul qn wn))
  rw [Nat.mul_comm 4,Nat.pow_mul,←Nat.mul_assoc N N,← Nat.pow_two,← Nat.pow_two,←Nat.pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)

theorem algebra (n a b m f l : Nat) :
    n*(a*a)*(b*m^7*(f*m^10)*(2*m*m)*l)=n*f*m^(7+10+2)*(a*a*b*2*l) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_two]
  ac_rfl

theorem size (z : Scale N t (threshold N 1 D) u x)
    (hn : 0<N) (up : W≤f*(x+1)^10) :
    Host.allowance N (D*u) (20*u) (x+1) (limit N u x*W) ≤ N*f*(x+1)^20*rho N D := by
  have d : u≤L N := z.digits hn
  have l : limit N u x≤3*L N*(x+1)^7 :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d))
  have g := Nat.succ_le_succ (Nat.mul_le_mul_left 20 d)
  have r := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
    (length z.two D)) (spanMono d)
  unfold Host.allowance Host.tax Host.rate
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left N (Nat.mul_le_mul g g))
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul l up)) r))
  apply Nat.le_trans _ (Nat.mul_le_mul_right (rho N D) (Nat.mul_le_mul_left (N*f)
    (Nat.pow_le_pow_right (Nat.succ_pos x) (by decide : 7+10+2≤20))))
  exact Nat.le_of_eq (algebra ..)
end Repair52
