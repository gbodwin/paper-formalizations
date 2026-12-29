import SubsetFT.RectangleInput
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}

variable {m N σ t : Nat}
theorem allocation (pa : 0 < a) (lt : a < t) (cap : t^2*(g+1) ≤ 2*(n*a)) :
    ∃ b, t ≤ a*b ∧ (Family.labels n a b g).length ≤ 41*n := by
  let b := t/a + 1
  have lo : t ≤ a*b := by
    have := (Nat.div_lt_iff_lt_mul pa).mp (show t/a < b by unfold b;omega)
    rw [Nat.mul_comm]
    omega
  have ub : a*b ≤ 2*t := by
    have := Nat.mul_div_le t a
    unfold b
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have pb : 1 ≤ b := Nat.succ_pos _
  have q : a*b*b*(g+1) ≤ 8*n := by
    apply Nat.le_of_mul_le_mul_right _ pa
    calc
      _ = (a*b)^2*(g+1) := by rw [Nat.pow_two];ac_rfl
      _ ≤ (2*t)^2*(g+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ub _)
      _ = 4*(t^2*(g+1)) := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ 4*(2*(n*a)) := Nat.mul_le_mul_left 4 cap
      _ = 8*n*a := by rw [show 8 = 4*2 by decide];ac_rfl
  have q' : a*b*b ≤ 8*n := by rw [Nat.mul_add,Nat.mul_one] at q;omega
  have k : a*b ≤ a*b*b := by simpa using Nat.mul_le_mul_left (a*b) pb
  have r : a ≤ a*b := by simpa using Nat.mul_le_mul_left a pb
  refine ⟨b,lo,?_⟩
  rw [Family.size,show a*(b*(b*(g+2)+1)) = a*b*b*(g+1)+a*b*b+a*b by
    rw [← Nat.mul_assoc a b,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,
      show g+2 = g+1+1 by omega,Nat.mul_add (a*b*b),Nat.mul_one],
    Nat.mul_add a b,Nat.mul_one]
  omega

theorem reduce (F : Box n g) (shape : Shape dir F.G) (hard : F.forces dir m)
    (sa : F.S.length ≤ a) (gap : F.T.length^2*(g+1) ≤ 2*(n*a))
    (hn : 0 < n) (room : 41*n ≤ N) (two : 2*a ≤ σ) (hi : σ ≤ N) :
    Result dir N σ m := by
  by_cases small : F.T.length ≤ a
  · apply pad (G := F.G) (S := F.S ++ F.T) hn (by omega)
      (by rw [List.length_append];omega) hi shape
    intro H pr
    apply hard H pr.1
    intro u hu v hv
    obtain ⟨_,q,l⟩ := (pr.2 .ok trivial u v
      ⟨List.mem_append_left _ hu,List.mem_append_right _ hv⟩ (F.d u v)).mp
      ⟨_,(F.opt u hu v hv).1.mono (fun _ _ e => ⟨e,trivial⟩),Nat.le_refl _⟩
    exact ⟨_,q.mono (cutSub _ _),l⟩
  obtain ⟨b,size,bound⟩ := allocation (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr F.ns) sa)
    (Nat.lt_of_not_ge small) gap
  obtain ⟨I,force⟩ := F.index shape sa size hard
  exact pad I.book.pos (Nat.le_trans bound room) (Nat.le_trans I.terminals.2.1 two) hi
    I.geometry (fun _ pr => I.transfer force pr)
end SubsetFT.Attach
