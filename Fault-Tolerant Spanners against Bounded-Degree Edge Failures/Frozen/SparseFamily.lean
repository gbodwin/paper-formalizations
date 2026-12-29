prelude
import WalkTransfer
namespace WalkMix
open LocalGraph
variable {n b u k m W : Nat}

theorem calibration (h : Range n b u k m) (lo : 41*u ≤ W) (hi : W ≤ 64*u) :
    2*n ≤ W*b ∧ W*b ≤ 4*n := by
  have hl := Nat.mul_le_mul_right b lo
  have hh := Nat.mul_le_mul_right b hi
  rw [Nat.mul_assoc,Nat.mul_comm u] at hl hh
  have hn := h.high
  have hp := h.low
  rw [Nat.mul_assoc] at hn hp
  omega

theorem family {s : Nat} (hs : 0 < s) :
    let r := 65536*s
    let u := 67108864*s^2
    let b := 985162418487296*s^3
    let W := r^2
    Range (r^5) b u s s ∧ 41*u ≤ W ∧ W ≤ 64*u ∧
    r^5 ≤ r^8 ∧ r^4 < r^5 - 1 ∧ r^2 = 64*u ∧ 2*b = 7*r^3 ∧
    (∀ b' k', ¬ Window (r^5) b' k' ∨ width b' k' ≠ W) := by
  intro r u b W
  have hr : 1 < r := by unfold r; omega
  have eu : r^2 = 64*u := by unfold r u; rw [Nat.mul_pow,← Nat.mul_assoc]
  have eb : 2*b = 7*r^3 := by unfold r b; rw [Nat.mul_pow,← Nat.mul_assoc,← Nat.mul_assoc]
  have hp : 0 < b := Nat.mul_pos (by decide) (Nat.pow_pos hs)
  have hu : s ≤ u := by
    have hh : s ≤ s^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hs
    unfold u; omega
  refine ⟨⟨hp,⟨492581209243648*s^3,by unfold b; omega⟩,hs,hu,?_,?_,Nat.le_refl _,?_,?_⟩,
    by unfold W; omega,by unfold W; omega,Nat.pow_le_pow_right (by omega) (by decide),?_,eu,eb,?_⟩
  · have hh : 0 < s^5 := Nat.pow_pos hs
    unfold b u r
    rw [Nat.mul_pow,← Nat.mul_assoc 16,Nat.mul_mul_mul_comm,← Nat.pow_add,show 3+2=5 by decide]; omega
  · unfold b u r
    rw [Nat.mul_pow,← Nat.mul_assoc 20,Nat.mul_mul_mul_comm,← Nat.pow_add,show 3+2=5 by decide]; omega
  · unfold b u
    rw [← Nat.mul_assoc 4,Nat.mul_assoc,Nat.mul_mul_mul_comm _ (s^2),← Nat.pow_add,
      ← Nat.pow_succ,show 2+2=Nat.succ 3 by decide]; omega
  · unfold b u
    rw [← Nat.mul_assoc 8,Nat.mul_assoc (8*985162418487296),Nat.mul_mul_mul_comm _ (s^2),
      ← Nat.pow_add,← Nat.pow_succ,show 2+2=Nat.succ 3 by decide]; omega
  · rw [Nat.pow_succ r 4]
    have hh : 2 ≤ r^4 := Nat.le_trans hr (by simpa using Nat.pow_le_pow_right (n:=r) (by omega) (by decide : 1 ≤ 4))
    have := Nat.mul_le_mul_left (r^4) hr
    omega
  · intro b' k'
    by_cases h : Window (r^5) b' k'
    · exact .inr (fun e => outside (by omega) h e)
    · exact .inl h

theorem log_budget {i : Nat} (hi : 11 ≤ i) :
    8*((((65536*2^i)^8).log2)+1)+2 ≤ 2^i := by
  have h : ((65536*2^i)^8).log2 < (16+i)*8+1 := by
    rw [show 65536=2^16 by decide,← Nat.pow_add,← Nat.pow_mul]
    apply (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))).mpr
    rw [Nat.pow_succ]; have := Nat.pow_pos (n := (16+i)*8) (by decide : 0 < 2); omega
  have e : 8*((16+i)*8+1)+2 ≤ 2^i := by
    clear h
    induction hi with
    | refl => decide
    | @step j hj ih => rw [Nat.pow_succ]; omega
  omega
end WalkMix
