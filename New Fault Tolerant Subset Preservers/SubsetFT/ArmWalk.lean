import SubsetFT.Arms
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}

namespace Family
open Tag
variable {F : Family n a b g dir} {i r h : Fin a} {j l : Fin b}

def limit (F : Family n a b g dir) (i r : Fin a) (j : Fin b) :=
  F.d i r j + arm g j + 2 + (b-(j.val+1))
abbrev broken (F : Family n a b g dir) (r : Fin a) (j : Fin b) :=
  F.book.avoid F.arc (spine r j.val)

theorem path (F : Family n a b g dir) (i r : Fin a) (j : Fin b) :
    Walk (F.broken r j) (unit _) (F.start i) (F.goal r) (F.limit i r j) := by
  have f := F.spine_in r (Nat.le_of_lt j.isLt)
  have w := Code.embed (H := F.broken r j) (fun v => F.key (old v))
    (fun _ _ e => Code.link f (F.old_in _) (F.old_in _) (by simp) (by simp) (.inl (.base e)))
    (F.opt i r j).1
  have q := Walk.step w (Code.link (R := F.arc) f (F.old_in _)
    (F.leg_in r j (Nat.zero_le _)) (by simp) (by simp) (.inl (.join r j)))
  have k := Code.chain (fun z => F.key (leg r j z)) q (Nat.zero_le (arm g j))
    (fun _ _ h => Code.link f (F.leg_in r j (by omega)) (F.leg_in r j h)
      (by simp) (by simp) (.inl (.next _ _ _ h)))
  have z := Walk.step k (Code.link (R := F.arc) f (F.leg_in r j (Nat.le_refl _))
    (F.spine_in r (show j.val+1 ≤ b from j.isLt)) (by simp) (by simp) (.inl (.top r j)))
  have p := Code.chain (fun d => F.key (spine r d)) z (show j.val+1 ≤ b from j.isLt) (by
    intro d lo hi
    exact Code.link f (F.spine_in r (by omega)) (F.spine_in r hi)
      (by simp;omega) (by simp;omega) (.inl (.move r d)))
  simp only [unit,Nat.sub_zero] at p
  unfold limit
  rw [show F.d i r j + arm g j + 2 = F.d i r j + 1 + arm g j + 1 by omega]
  exact p

variable {H : Rel F.book.nodes.length}
def low (F : Family n a b g dir) (i r : Fin a) (j : Fin b) (h : Fin a) (z m : Nat) :=
  F.d i r j < m ∧
    (h = r → j.val < z → F.d i r j + arm g j + 2 + z < m + (j.val+1))
def state (F : Family n a b g dir) (H : Rel F.book.nodes.length)
    (i r : Fin a) (j : Fin b) : Tag n a b → Nat → Prop
  | .old v, m => F.d i r j < m ∨ Within (F.reduced H) (unit n) (F.s i) v m
  | .spine h z, m => F.low i r j h z m
  | .leg h l p, m =>
    (∃ d, Walk (F.reduced H) (unit n) (F.s i) (F.t h l) d ∧ d+1+p ≤ m) ∨
    F.d i r j + 1 + p < m ∨
    ∃ e, F.low i r j h (l.val+1) e ∧ e+1+arm g l ≤ m+p

theorem costly (sub : Sub (F.reduced H) F.G)
    (no : ¬Within (F.reduced H) (unit n) (F.s i) (F.t r j) (F.d i r j))
    {m : Nat} (w : F.state H i r j (leg h l (arm g l)) m) :
    F.low i r j h (l.val+1) (m+1) := by
  rcases w with ⟨d,q,le⟩|hi|⟨e,⟨a,k⟩,le⟩
  · have dist := (F.opt i h l).2 (q.mono sub)
    have gap := F.gap i r j i h l
    have small : g+2 ≤ arm g l := by
      unfold arm;rw [Nat.succ_mul l.val];omega
    refine ⟨by omega,?_⟩
    rintro rfl hj
    by_cases same : j = l
    · subst l
      have k : F.d i h j < d := Nat.lt_of_not_ge (fun le => no ⟨_,q,le⟩)
      omega
    have lt : j.val+1 ≤ l.val := by have := Fin.val_ne_of_ne same;omega
    have a : (j.val+1)*(g+1) ≤ l.val*(g+1) := Nat.mul_le_mul_right _ lt
    unfold arm at *
    simp only [Nat.mul_add,Nat.mul_one,Nat.succ_mul] at *
    omega
  · refine ⟨by omega,?_⟩
    intro _ hj
    have a : (j.val+1)*(g+1) ≤ (l.val+1)*(g+1) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold arm at hi ⊢
    simp only [Nat.mul_add,Nat.mul_one] at hi a ⊢
    omega
  · exact ⟨by omega,fun eq hj => by have := k eq hj;omega⟩
end Family
end SubsetFT.Attach
