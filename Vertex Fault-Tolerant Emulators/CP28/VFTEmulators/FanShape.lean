import VFTEmulators.CheckpointSeventeen
namespace VFTEmulators.Gadget
open Finset
open scoped Classical ENNReal
noncomputable section
inductive N (m p : ℕ) where
 | u | v | w | z | r | t | x (i : Fin m) | a (i : Fin m) | y (i : Fin m) | iso (i : Fin p)
 deriving DecidableEq, Fintype
open N
variable {m p : ℕ}
theorem size (m p : ℕ) : Fintype.card (N m p) = 3*m + 6 + p := by
  rw [← Fintype.card_congr (N.proxyTypeEquiv m p)]
  simp
  omega
abbrev Net (m : ℕ) := Finset (Fin m × Fin m)
def tag (J : Net m) : N m p → N m p → ℕ
 | .u,.w | .w,.u | .u,.r | .r,.u | .u,.t | .t,.u | .u,.z | .z,.u => 1
 | .z,.y _ | .y _,.z | .w,.x _ | .x _,.w | .w,.a _ | .a _,.w => 2
 | .r,.x _ | .x _,.r => 3
 | .t,.x _ | .x _,.t => 4
 | .v,.y _ | .y _,.v => 5
 | .a i,.y j | .y j,.a i => if (i,j) ∈ J then 6 else 0
 | .u,.x _ | .x _,.u => 7
 | .u,.v | .v,.u => 8
 | _,_ => 0
variable (J : Net m)
theorem flip (i j : N m p) : tag J i j = tag J j i := by cases i <;> cases j <;> rfl
def block : Sym2 (N m p) → ℕ := Sym2.lift ⟨tag J,flip J⟩
def input (p : ℕ) := (univ : Graph (N m p)).filter fun e => 0 < block J e
theorem mem (i j : N m p) : s(i,j) ∈ input J p ↔ 0 < tag J i j := by
  rw [input,mem_filter];exact and_iff_right (mem_univ _)
theorem simple (i j : N m p) (h : s(i,j) ∈ input J p) : i ≠ j := by
  rw [mem] at h
  rintro rfl;cases i <;> exact (lt_irrefl 0 h)
def W (e : Sym2 (N m p)) : ℝ≥0∞ := if block J e = 8 then 17/16 else 1
def costW (i j : N m p) : ℝ≥0∞ := if tag J i j = 8 then 17/16 else 1
def rank (e : Sym2 (N m p)) :=
  block J e * Fintype.card (Sym2 (N m p)) + (Fintype.equivFin _ e).val
theorem sooner {e g : Sym2 (N m p)} (h : block J e < block J g) :
    rank J e < rank J g := by
  have z := Nat.mul_le_mul_right (Fintype.card (Sym2 (N m p))) h
  change (block J e + 1)*_ ≤ _ at z
  rw [Nat.succ_mul] at z
  unfold rank
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Fintype.equivFin _ e).isLt _) (z.trans (Nat.le_add_right ..))
theorem monotone {e g : Sym2 (N m p)} (h : rank J e ≤ rank J g) :
    block J e ≤ block J g := le_of_not_gt fun a => h.not_gt (sooner J a)
theorem unique : Function.Injective (rank (p := p) J) := by
  intro e g h
  have t := le_antisymm (monotone J h.le) (monotone J h.ge)
  unfold rank at h
  rw [t] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))
end
end VFTEmulators.Gadget
