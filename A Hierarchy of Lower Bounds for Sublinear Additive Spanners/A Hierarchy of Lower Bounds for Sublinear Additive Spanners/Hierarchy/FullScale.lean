import Hierarchy.LongEnds
set_option autoImplicit false
namespace Hierarchy.Upper.FullBlock
variable {i K R p C I : ℕ}

/-- A wider interval inside the original bridge cutoffs. -/
def width (R i : ℕ) := (R*(R+6)+2)*(R+3)^(i-2)

def saving (R i : ℕ) := 16*(R+3)^(i-2)

theorem saving_next (hi : 2 ≤ i) : saving R (i+1) = (R+3)*saving R i := by
  unfold saving
  rw [show i+1-2=i-2+1 by omega,pow_succ]
  ring

theorem cover (hr : 4 ≤ R) (i : ℕ) : saving R i ≤ 4 * width R i := by
  unfold saving width
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem next (hi : 2 ≤ i) : width R (i+1) = (R+3)*width R i := by
  unfold width
  rw [show i+1-2=i-2+1 by omega,pow_succ]
  ring

theorem positive (_hr : 4 ≤ R) (i : ℕ) : 0 < width R i := by
  unfold width
  positivity

theorem room (hr : 4 ≤ R) (hi : 2 ≤ i) :
    (R*(R+3)+2*(R+4))*width R i ≤ R*(R+4)^(i+1) := by
  induction i,hi using Nat.le_induction with
  | base =>
    simp only [width,Nat.sub_self,pow_zero,mul_one]
    norm_num
    nlinarith [Nat.zero_le (R^3)]
  | succ i hi ih =>
    rw [next hi,pow_succ _ (i+1)]
    linarith only [Nat.mul_le_mul_left (R+3) ih,Nat.zero_le (R*(R+4)^(i+1))]

theorem within (hr : 4 ≤ R) (hi : 2 ≤ i)
    (h : R * I ≤ (R+4)*width R i) :
    (R+3)*width R i + 2*I ≤ (R+4)^(i+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R by omega)
  linarith only [room hr hi,h]

theorem advance_cost {s : ℕ} (q : s ≤ 4*p) (hi : 2 ≤ i) (h : R*C+s ≤ 4*i*p) (a : R*I ≤ (R+4)*p) :
    R*max ((R+3)*C) ((R+2)*C+4*I) + (R+3)*s ≤ 4*(i+1)*((R+3)*p) := by
  rcases max_choice ((R+3)*C) ((R+2)*C+4*I) with e|e <;> rw [e]
  · linarith only [Nat.mul_le_mul_left (R+3) h,Nat.zero_le ((R+3)*p)]
  · linarith only [Nat.mul_le_mul_left (R+2) h,a,q,Nat.mul_le_mul_right p hi,Nat.zero_le p]

theorem advance_access (a : R*I ≤ (R+4)*p) :
    R*((R+3)*p+3*I) ≤ (R+4)*((R+3)*p) := by
  linarith only [a,Nat.zero_le (R*p)]
end Hierarchy.Upper.FullBlock
