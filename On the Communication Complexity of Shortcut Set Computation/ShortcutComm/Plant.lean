import ShortcutComm.Signal

/-! Hard inputs for DISJ. The selector z gives each random bit of w to
one player. The other player's bit at that coordinate is zero. We also
use four experiments overwriting a specified coordinate on both sides. -/

namespace ShortcutComm.Info
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] {r : ℕ}

def flip (i : I) : Cube I ≃ Cube I where
  toFun w j := if j = i then !(w j) else w j
  invFun w j := if j = i then !(w j) else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h]

@[simp] theorem flip_self (i : I) (w : Cube I) : flip i w i = !(w i) := by simp [flip]

theorem flip_other {i j : I} (h : j ≠ i) (w : Cube I) : flip i w j = w j := by simp [flip,h]

def left (z w : Cube I) : Cube I := fun i => if z i then false else w i
def right (z w : Cube I) : Cube I := fun i => if z i then w i else false

def X (z w : Cube I) (i : I) (a : Bool) : Cube I :=
  fun j => if j = i then a else left z w j

def Y (z w : Cube I) (i : I) (b : Bool) : Cube I :=
  fun j => if j = i then b else right z w j

def base (f : Cube I → Cube I → Label r) (z w : Cube I) := f (left z w) (right z w)

def plant (f : Cube I → Cube I → Label r) (z : Cube I) (i : I) (a b : Bool)
    (w : Cube I) := f (X z w i a) (Y z w i b)

theorem base_eq (f : Cube I → Cube I → Label r) (z w : Cube I) (i : I) :
    base f z w = if w i then plant f z i (!(z i)) (z i) w else plant f z i false false w := by
  have e1 : X z w i (left z w i) = left z w := by
    funext j; by_cases h : j = i <;> simp [X,h]
  have e2 : Y z w i (right z w i) = right z w := by
    funext j; by_cases h : j = i <;> simp [Y,h]
  have he : base f z w = plant f z i (left z w i) (right z w i) w := by
    rw [plant,e1,e2]; rfl
  rw [he]
  cases hz : z i <;> cases hw : w i <;> simp [left,right,hz,hw]

theorem plant_flip (f : Cube I → Cube I → Label r) (z w : Cube I) (i : I) (a b : Bool) :
    plant f z i a b (flip i w) = plant f z i a b w := by
  unfold plant
  congr 1
  · funext j; by_cases h : j = i <;> simp [X,left,h,flip]
  · funext j; by_cases h : j = i <;> simp [Y,right,h,flip]

theorem plant_selector (f : Cube I → Cube I → Label r) (z w : Cube I) (i : I) (a b : Bool) :
    plant f (flip i z) i a b w = plant f z i a b w := by
  unfold plant
  congr 1
  · funext j; by_cases h : j = i <;> simp [X,left,h,flip]
  · funext j; by_cases h : j = i <;> simp [Y,right,h,flip]

variable [Fintype I]

def mass (f : Cube I → Cube I → Label r) (z : Cube I) (i : I) (t : Label r) (a b : Bool) :=
  ∑ w, indicator (plant f z i a b w) t

theorem mass_nn (f : Cube I → Cube I → Label r) (z : Cube I) (i : I) (t : Label r)
    (a b : Bool) : 0 ≤ mass f z i t a b :=
  sum_nonneg (fun _ _ => indicator_nonneg _ _)

theorem mass_selector (f : Cube I → Cube I → Label r) (z : Cube I) (i : I)
    (t : Label r) (a b : Bool) : mass f (flip i z) i t a b = mass f z i t a b := by
  simp only [mass,plant_selector]

theorem mass_bias (f : Cube I → Cube I → Label r) (z : Cube I) (i : I) (t : Label r) :
    mass f z i t false false - mass f z i t (!(z i)) (z i) = 2 * bias (base f z) i t := by
  let g : Cube I → ℝ := fun w => indicator (base f z w) t * sign (w i)
  change _ = 2 * (∑ w, g w)
  rw [two_mul]
  have he : (∑ w, g w) + (∑ w, g w) = ∑ w, (g w + g (flip i w)) := by
    rw [sum_add_distrib,(flip i).sum_comp g]
  rw [he,mass,mass,←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold g
  rw [base_eq f z w i,base_eq f z (flip i w) i]
  simp only [flip_self,plant_flip]
  cases h : w i <;> simp [sign] <;> ring

end
end ShortcutComm.Info
