prelude
import Pointwise

namespace ExactOrder
open JointCover Host SparseHost Moving Uniform
variable {s u n p a r q L ell : Nat}

/-- The only rigidity assumption used at a given order. L includes the
conductance compensation and the permitted polylogarithmic loss. -/
def Hypothesis (n s L ell : Nat) :=
  ∀ r d : Nat, n ≤ r^(92*s) → L*r ≤ d → ExactRigid n d s ell

def overhead (p L : Nat) := 2*(L+p+5)

theorem choose_root (hn : 0 < n) (ha : 0 < a) :
    ∃ r : Nat, 2 ≤ r ∧ n ≤ r^a ∧ r^a ≤ 2^a*n := by
  let j := n.log2 / a
  have hlo := Nat.mul_div_le n.log2 a
  have hhi : n.log2 < (j+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  refine ⟨2^(j+1),Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (Nat.succ_pos _),?_⟩
  rw [← Nat.pow_mul]
  refine ⟨Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt hn)).mp hhi),?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left (2^a) (Nat.log2_self_le (Nat.ne_of_gt hn)))
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]
  unfold j; omega

theorem fits {b : Nat} (hn : 0 < n) (ha : 0 < a)
    (hr : r^a ≤ 2^a*n) (hb : 2*b ≤ a) (hcap : (2*q)^(2*b) ≤ n) :
    (q*r)^b ≤ n := by
  have h : (q*r)^a ≤ (2*q)^a*n := by
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_comm (2^a),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  have hm : ((q*r)^b)^(2*a) ≤ n^(2*a) := by
    rw [← Nat.pow_mul,show b*(2*a)=a*(2*b) by ac_rfl,Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left h (2*b))
    rw [Nat.mul_pow,← Nat.pow_mul, Nat.mul_comm a (2*b),Nat.pow_mul]
    rw [Nat.two_mul a,Nat.pow_add n]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hcap a) (Nat.pow_le_pow_right hn hb)
  exact (Nat.pow_le_pow_iff_left (by omega : 2*a ≠ 0)).mp hm

theorem pointwise_floor (hn : 0 < n) (hu : 0 < u) (hup : u ≤ p)
    (hs : 22*u ≤ s) (hcap : overhead p L ^ (2048*u) ≤ n) (hi : Hypothesis n s L ell) :
    (u+2)^(504*u) ≤ ell := by
  obtain ⟨r,hr,hrn,hrb⟩ := choose_root hn (show 0 < 92*s by omega)
  let z := L+p+5
  have hf : (z*r)^(2*(504*u+1)+2) ≤ n := by
    apply fits hn (by omega) hrb (by omega)
    exact Nat.le_trans (Nat.pow_le_pow_right (by unfold z; omega) (by omega)) hcap
  have hd : u+2+3 ≤ z*r := Nat.le_trans (by unfold z; omega : u+2+3 ≤ z)
    (Nat.le_mul_of_pos_right _ (by omega))
  exact floor_at_order (by omega) hd hf (by omega) (hi r _ hrn (Nat.mul_le_mul_right _ (by unfold z; omega)))

theorem pointwise_stretch (hn : 0 < n) (hu : 0 < u) (hup : u ≤ p)
    (hs : 22*u ≤ s) (hcap : overhead p L ^ (2048*u) ≤ n) (hi : Hypothesis n s L ell) :
    (outL u)^(40*u+2) ≤ ell := by
  have hb : outL u ≤ (u+2)^12 := by
    rw [(shape u).2,show 12 = 9+3 by rfl,Nat.pow_add]
    have hx := Nat.pow_le_pow_left (show 3 ≤ u+2 by omega) 9
    exact Nat.mul_le_mul (Nat.le_trans (by decide : 16000 ≤ 3^9) hx)
      (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_trans (Nat.pow_le_pow_left hb _)
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
    (pointwise_floor hn hu hup hs hcap hi)

theorem choose_depth (hn : 0 < n) (q v : Nat) :
    ∃ u, u ≤ v ∧ q^(2048*u) ≤ n ∧ (u = v ∨ n < q^(2048*(u+1))) := by
  induction v with
  | zero => exact ⟨0,by simp,by simp; omega,.inl rfl⟩
  | succ v ih =>
    by_cases h : q^(2048*(v+1)) ≤ n
    · exact ⟨v+1,Nat.le_refl _,h,.inl rfl⟩
    obtain ⟨u,hu,hb,he⟩ := ih
    refine ⟨u,by omega,hb,.inr ?_⟩
    rcases he with rfl|he
    · exact Nat.lt_of_not_le h
    · exact he

theorem cap_digits (hp : p = n.log2+1) (h : overhead p L ^ (2048*u) ≤ n) : u ≤ p := by
  have h1 : 2^u ≤ n := Nat.le_trans
    (Nat.le_trans (Nat.pow_le_pow_left (by unfold overhead; omega : 2 ≤ overhead p L) u)
      (Nat.pow_le_pow_right (by unfold overhead; omega) (by omega))) h
  have h2 := Nat.lt_of_le_of_lt h1 Nat.lt_log2_self
  exact Nat.le_of_lt (by rw [hp]; exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2)

theorem capped_price (hn : 0 < n) (hp : p = n.log2+1) (hu : 0 < u)
    (hq : 0 < q) (h : n < q^(2048*(u+1))) :
    root p u ^ 10 ≤ 1024 * q^2050 := by
  have hr := integer_root hn hu
  rw [← hp] at hr
  generalize hh : (2050 : Nat) = z
  apply (Nat.pow_le_pow_iff_left (by omega : 2*u ≠ 0)).mp
  rw [Nat.mul_pow 1024 (q^z) (2*u),← Nat.pow_mul q z (2*u)]
  exact Nat.le_trans hr (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_lt h)
    (Nat.pow_le_pow_right hq (by rw [← hh]; omega))))
end ExactOrder
