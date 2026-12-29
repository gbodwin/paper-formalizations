import SubsetFT.Codec
namespace SubsetFT.Transfer
open Rect
variable {n k : Nat}

inductive Label (n k : Nat) where
  | base (v : Fin n)
  | line (a : Nat)
  | left (i : Fin k) (a : Nat)
  | right (j : Fin k) (a : Nat)
deriving DecidableEq
namespace Hard
open Label
variable {i j h l : Fin k}
def earlier (F : Hard n k) (i j l : Fin k) :=
  F.d i j < F.d i l ∨ F.d i j = F.d i l ∧ j.val < l.val
instance (F : Hard n k) (i j l : Fin k) : Decidable (F.earlier i j l) := by unfold earlier; infer_instance
def prev (F : Hard n k) (i j : Fin k) :=
  (List.finRange k).filter fun l => decide (F.earlier i l j)
def idx (F : Hard n k) (i j : Fin k) := (F.prev i j).length

theorem mem {F : Hard n k} : l ∈ F.prev i j ↔ F.earlier i l j := by simp [prev]

theorem before {F : Hard n k} (w : F.earlier i j l) : F.idx i j < F.idx i l := by
  have nd : (j::F.prev i j).Nodup := List.nodup_cons.mpr
    ⟨fun h => by have := mem.mp h;unfold earlier at this;omega,
      (List.nodup_finRange _).sublist List.filter_sublist⟩
  apply nd.length_le_of_subset
  intro z hz
  apply mem.mpr
  rcases List.mem_cons.mp hz with rfl|hz
  · exact w
  have := mem.mp hz
  unfold earlier at *
  omega

theorem lt (F : Hard n k) (i j : Fin k) : F.idx i j < k := by
  have nd : (j::F.prev i j).Nodup := List.nodup_cons.mpr
    ⟨fun h => by have := mem.mp h;unfold earlier at this;omega,
      (List.nodup_finRange _).sublist List.filter_sublist⟩
  have := nd.length_le_of_subset (l₂ := List.finRange k) (fun _ _ => List.mem_finRange _)
  rwa [List.length_finRange] at this

def last (k : Nat) := 2*(k*k)
def start (i : Fin k) := 2*(i.val*k)
def slot (F : Hard n k) (i j : Fin k) := start i + 2*F.idx i j
def out (F : Hard n k) (i j : Fin k) := F.slot i j + 2
def fail (F : Hard n k) (i j : Fin k) := F.slot i j + 1
def row (i : Fin k) := i.val*(4*k)
def price (i : Fin k) := last k + (k-i.val)*(4*k)
def L (i : Fin k) := price i - start i
def R (F : Hard n k) (i j : Fin k) := F.out i j + row i + F.idx i j
def limit (F : Hard n k) (i j : Fin k) := price i + 2 + F.d i j + 2 + row i + F.idx i j + last k

theorem row_le (F : Hard n k) (i j : Fin k) : F.out i j ≤ 2*((i.val+1)*k) := by
  have := F.lt i j
  unfold out slot start
  rw [Nat.succ_mul i.val k]
  omega
theorem last_le (F : Hard n k) (i j : Fin k) : F.out i j ≤ last k :=
  Nat.le_trans (F.row_le i j) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ i.isLt))
theorem order (F : Hard n k) (hi : h.val < i.val) (j : Fin k) :
    F.out h j ≤ start i := Nat.le_trans (F.row_le h j)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi))
theorem addL (i : Fin k) : start i + L i = price i := by
  have le : start i ≤ last k := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt i.isLt))
  unfold L price;omega
theorem lbound (i : Fin k) : L i ≤ 8*(k*k) := by
  have a := Nat.mul_le_mul_right (4*k) (Nat.sub_le k i.val)
  rw [Nat.mul_left_comm k 4] at a
  unfold L price last;omega
theorem rbound (F : Hard n k) (i j : Fin k) : F.R i j ≤ 8*(k*k) := by
  have a := Nat.mul_le_mul_right (4*k) (Nat.le_of_lt i.isLt)
  rw [Nat.mul_left_comm k 4] at a
  have := F.lt i j
  have := F.last_le i j
  have : k ≤ k*k := by simpa using Nat.mul_le_mul_left k (show 1 ≤ k from F.pos)
  unfold R row last at *
  omega

theorem identify (F : Hard n k) {r : Fin k} {b : Nat}
    (head : r.val ≤ i.val) (tail : F.fail i j < F.out h l)
    (walk : F.d r l ≤ b)
    (cost : price r + 2 + b + F.R h l + 2 + last k ≤ F.limit i j + F.out h l) :
    r = i ∧ h = i ∧ l = j ∧ b ≤ F.d i j := by
  have ih : i.val ≤ h.val := by
    apply Nat.le_of_not_gt
    intro e
    have := F.order e l
    unfold fail slot at tail
    omega
  have gap := F.gap i j r l
  have rowLe := Nat.mul_le_mul_right (4*k) ih
  have rank := F.lt i j
  have source : r = i := by
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    have h' := Nat.mul_le_mul_right (4*k) (show k-i.val+1 ≤ k-r.val by omega)
    rw [Nat.succ_mul] at h'
    unfold limit R row price at *
    omega
  subst r
  have same : h = i := by
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    have h' := Nat.mul_le_mul_right (4*k) (show i.val+1 ≤ h.val by omega)
    rw [Nat.succ_mul] at h'
    unfold limit R row at *
    omega
  subst h
  have le : F.idx i j ≤ F.idx i l := by unfold fail out slot at tail;omega
  have dd : F.d i j ≤ F.d i l := Nat.le_of_not_gt (fun h =>
    Nat.not_lt_of_le le (before (F := F) (i := i) (j := l) (l := j) (.inl h)))
  unfold limit R at cost
  have eq : F.d i j = F.d i l := by omega
  have ord : F.idx i j = F.idx i l := by omega
  have same : l = j := by
    apply Fin.ext
    have a : ¬l.val < j.val := fun h => Nat.not_lt_of_le le
      (before (F := F) (i := i) (j := l) (l := j) (.inr ⟨eq.symm,h⟩))
    have b : ¬j.val < l.val := fun h => Nat.not_lt_of_le (Nat.le_of_eq ord.symm)
      (before (F := F) (i := i) (j := j) (l := l) (.inr ⟨eq,h⟩))
    omega
  exact ⟨rfl,rfl,same,by omega⟩
end Hard
end SubsetFT.Transfer
