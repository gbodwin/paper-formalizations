import VFTEmulators.CheckpointTwentyOne
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000

structure Spec where
  g : ℕ
  m : ℕ
  h : ℕ
  p : ℕ
  q : ℕ
  pad : ℕ
def Spec.d (c : Spec) := c.g*c.m
def Spec.f (c : Spec) := c.h+c.q
abbrev I (c : Spec) := Fin c.g × Fin c.m
abbrev J (c : Spec) := Fin c.g × Fin c.h
abbrev K (c : Spec) := Fin c.p
abbrev L (c : Spec) := Fin c.q
inductive Node (c : Spec)
 | u | v | z | x (i : I c) | y (i : I c) | w (k : K c) | a (j : J c)
 | r (l : L c) | t (i : I c) (l : L c) | iso (n : Fin c.pad)
 deriving DecidableEq, Fintype
open Node
variable {c : Spec}
theorem order (c : Spec) : Fintype.card (Node c) =
    3 + 2*c.d + c.p + c.g*c.h + c.q + c.d*c.q + c.pad := by
  rw [← Fintype.card_congr (Node.proxyTypeEquiv c)]
  simp [I,J,K,L,Spec.d]
  ring
def tag : Node c → Node c → ℕ
 | x _,w _ | w _,x _ => 1
 | y i,a j | a j,y i => if i.1 = j.1 then 1 else 0
 | a _,w _ | w _,a _ => 2
 | v,a _ | a _,v => 3
 | v,z | z,v | v,r _ | r _,v => 4
 | x _,z | z,x _ => 5
 | x _,u | u,x _ => 6
 | t _ l,r b | r b,t _ l => if l = b then 7 else 0
 | t i _,y j | y j,t i _ => if i = j then 8 else 0
 | y _,v | v,y _ => 9
 | u,v | v,u => 10
 | _,_ => 0
theorem flip (i j : Node c) : tag i j = tag j i := by cases i <;> cases j <;> rfl
def block : Sym2 (Node c) → ℕ := Sym2.lift ⟨tag,flip⟩
theorem pair (i j : Node c) : block s(i,j) = tag i j := rfl
def input (c : Spec) := (univ : Graph (Node c)).filter fun e => 0 < block e
theorem mem (i j : Node c) : s(i,j) ∈ input c ↔ 0 < tag i j := by simp [input,pair]
theorem simple (i j : Node c) (h : s(i,j) ∈ input c) : i ≠ j := by
  rw [mem] at h
  rintro rfl;cases i <;> exact lt_irrefl 0 h
def price (j : ℕ) : ℝ≥0∞ :=
  if j ≤ 1 then 1 else if j < 10 then 33/32 else 17/16
def W (e : Sym2 (Node c)) := price (block e)
def costW (i j : Node c) := price (tag i j)
def rank (e : Sym2 (Node c)) :=
  block e * Fintype.card (Sym2 (Node c)) + (Fintype.equivFin _ e).val
theorem sooner {e g : Sym2 (Node c)} (h : block e < block g) :
    rank e < rank g := by
  have z1 := Nat.mul_le_mul_right (Fintype.card (Sym2 (Node c))) h
  change (block e + 1)*_ ≤ _ at z1
  rw [Nat.succ_mul] at z1
  unfold rank
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Fintype.equivFin _ e).isLt _) (z1.trans (Nat.le_add_right ..))
theorem monotone {e g : Sym2 (Node c)} (h : rank e ≤ rank g) :
    block e ≤ block g := le_of_not_gt fun a => h.not_gt (sooner a)
theorem unique : Function.Injective (rank (c := c)) := by
  intro e g h
  have t1 := le_antisymm (monotone h.le) (monotone h.ge)
  unfold rank at h
  rw [t1] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

end
end VFTEmulators.Overflow
