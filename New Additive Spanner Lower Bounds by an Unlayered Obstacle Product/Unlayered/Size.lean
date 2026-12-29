import Unlayered.MeshGap
namespace Unlayered.Pairwise.Param
noncomputable section
variable (P : Param)

theorem exact_J : P.J = P.c^105*(2*P.L+1) := by
  have hr := Nat.mul_div_cancel' P.re
  have hh : P.h/2 = 2*P.c^2*P.L + P.c^2 := by
    have hf := Nat.mul_div_cancel' P.he
    unfold h at *
    linarith only [hf]
  unfold J β
  rw [hh,show 2*P.c*(P.r/2*(2*P.c^2*P.L+P.c^2)) =
    P.c*(2*(P.r/2))*(2*P.c^2*P.L+P.c^2) by ring,hr,r]
  ring

theorem jl : 2*(P.c^105*P.L) ≤ P.J ∧ P.J ≤ 3*(P.c^105*P.L) := by
  rw [P.exact_J]
  have h₁ : P.c^105 ≤ P.c^105*P.L := Nat.le_mul_of_pos_right _ P.lp
  constructor <;> linarith only [h₁, Nat.zero_le (P.c^105)]

theorem area : P.w*P.h ≤ 12*P.c^104*P.L^2 := by
  have hw : P.w ≤ 2*P.L*P.c^102 := by
    have h₁ := Nat.le_mul_of_pos_left P.r P.lp
    change P.L*P.r + P.r/2 ≤ 2*P.L*P.r
    rw [mul_assoc]
    omega
  have hh : P.h ≤ 6*P.c^2*P.L := by
    unfold h
    linarith only [Nat.le_mul_of_pos_right (P.c^2) P.lp]
  exact (Nat.mul_le_mul hw hh).trans_eq (by ring)

/-- Use a square error scale, so the lattice side is an explicit integer. -/
def side (s : ℕ) := 262144*P.c^54*s

theorem span {s : ℕ} (hs : P.t = s^2) :
    (P.side s)^2 = 64*(P.c^105*P.L) := by
  unfold side L m
  rw [hs]
  ring

def dense {s : ℕ} (hs : P.t = s^2) : Mesh P where
  n := P.side s
  pos := by
    have hp := P.pos
    rw [hs] at hp
    have : 0 < s := Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
    have := P.cp
    unfold side
    positivity
  lo := by rw [P.span hs]; linarith only [P.jl.2,Nat.zero_le (P.c^105*P.L)]
  hi := by rw [P.span hs]; linarith only [P.jl.1]

theorem radius_bound {s : ℕ} (hs : P.t = s^2) :
    (P.dense hs).A ≤ 2^60*P.c^163*s^3 := by
  change 512*P.c*P.J*P.side s ≤ _
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ P.jl.2)).trans ?_
  unfold L m side
  rw [hs]
  calc
    _ = 432345564227567616*P.c^163*s^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem seventh {s : ℕ} (hs : P.t = s^2) :
    2*((4*P.t*(P.dense hs).A)*(4*P.t*(P.dense hs).A)*(P.w*P.h)) ≤
      (2^28*P.c^80*P.t)^7 := by
  have h₁ := Nat.mul_le_mul_left (4*P.t) (P.radius_bound hs)
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) P.area)).trans ?_
  unfold L m
  rw [hs]
  calc
    _ = (384*2^180)*P.c^436*s^14 := by ring
    _ ≤ 2^196*P.c^560*s^14 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right P.cp (by decide)))
    _ = _ := by ring

end
end Unlayered.Pairwise.Param
