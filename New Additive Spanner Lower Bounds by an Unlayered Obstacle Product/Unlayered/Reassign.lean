import Unlayered.Translated
namespace Unlayered.LP
open Inner Finset
noncomputable section
variable {r c i : ℤ} {b : ℝ}

def assign (i : ℤ) (R L : ℝ) (j : ℤ) :=
  (if j = i+1 then R else 0) + (if j = i-1 then L else 0)
def changeWeights (i : ℤ) (R L : ℝ) (w : Var → ℝ) (j : Var) :=
  if j.1 then assign i R L j.2 else w j

theorem impulse {j : ℤ} {u : ℝ} (hu : u ≠ 0 → Valid c j) (f : ℤ → ℝ) :
    (∑ k ∈ indices c, (if k = j then u else 0) * f k) = u*f j := by
  by_cases h : u = 0
  · simp [h]
  have hj : j ∈ indices c := mem_Icc.mpr (hu h)
  simp [ite_mul,hj]

theorem eval_assign {R L : ℝ} (hR : R ≠ 0 → Valid c (i+1)) (hL : L ≠ 0 → Valid c (i-1))
    (f : ℤ → ℝ) : dot (indices c) (assign i R L) f = R*f (i+1)+L*f (i-1) := by
  simp only [dot,assign,add_mul,sum_add_distrib,impulse hR f,impulse hL f]

theorem eval_change {R L : ℝ} (hR : R ≠ 0 → Valid c (i+1)) (hL : L ≠ 0 → Valid c (i-1))
    (w f : Var → ℝ) :
    dot (domain c) (changeWeights i R L w) f =
      R*f (true,i+1)+L*f (true,i-1) +
      dot (indices c) (fun j => w (false,j)) (fun j => f (false,j)) := by
  rw [split]
  exact congrArg (· + dot (indices c) (fun j => w (false,j)) (fun j => f (false,j)))
    (eval_assign hR hL (fun j => f (true,j)))

theorem qx_right (j : ℤ) : (qx r c i (true,j) : ℝ) = (j : ℝ)-i := by
  simp [qx,X]

theorem qy_right (j : ℤ) : (qy c i (true,j) : ℝ) = (Y c j : ℝ)-Y c i := by simp [qy]

theorem proposition16 (hi : Valid c i) {w : Var → ℝ} (hw : feasible r c i b w) :
    let R := rightMass (indices c) (fun j => w (true,j)) i
    let L := leftMass (indices c) (fun j => w (true,j)) i
    let v := changeWeights i R L w
    feasible r c i b v ∧
    dot (domain c) w (fun j => (qy c i j : ℝ)) ≤ dot (domain c) v (fun j => (qy c i j : ℝ)) ∧
    (∀ j, v (false,j) = w (false,j)) ∧ (∀ j, v (true,j) ≠ 0 → j = i+1 ∨ j = i-1) := by
  let R := rightMass (indices c) (fun j => w (true,j)) i
  let L := leftMass (indices c) (fun j => w (true,j)) i
  have hs : ∀ j ∈ indices c, Valid c j := fun _ h => mem_Icc.mp h
  have hh : ∀ j ∈ indices c, 0 ≤ w (true,j) := fun j hj => hw.1 _ ((domain_iff _).mpr (hs j hj))
  obtain ⟨hr,hl,hR,hL,hx,hy⟩ := neighborTransfer hi hs hh
    (dot (indices c) (fun j => w (false,j)) (fun j => (qx r c i (false,j) : ℝ)))
    (dot (indices c) (fun j => w (false,j)) (fun j => (qy c i (false,j) : ℝ)))
  have hr' : R ≠ 0 → Valid c (i+1) := fun h => (hR h).1
  have hl' : L ≠ 0 → Valid c (i-1) := fun h => (hL h).1
  refine ⟨⟨?_,?_⟩,?_,fun _ => rfl,?_⟩
  · rintro ⟨b,j⟩ hj
    cases b
    · exact hw.1 _ hj
    · change 0 ≤ assign i R L j
      unfold assign
      split_ifs <;> linarith only [show 0 ≤ R from hr,show 0 ≤ L from hl]
  · rw [← hw.2,eval_change hr' hl',split w]
    simp only [qx_right,Int.cast_add,Int.cast_one,Int.cast_sub]
    change _ = R-L+_ at hx
    rw [hx];ring
  · rw [eval_change hr' hl',split w]
    simp only [qy_right]
    have h₁ : R*((Y c (i+1) : ℝ)-Y c i) = -(i : ℝ)*R := by
      by_cases h : R = 0
      · rw [h,zero_mul,mul_zero]
      rw [show (Y c (i+1) : ℝ)-Y c i = -(i : ℝ) by exact_mod_cast (hR h).2,mul_comm]
    have h₂ : L*((Y c (i-1) : ℝ)-Y c i) = ((i : ℝ)-1)*L := by
      by_cases h : L = 0
      · rw [h,zero_mul,mul_zero]
      rw [show (Y c (i-1) : ℝ)-Y c i = (i : ℝ)-1 by exact_mod_cast (hL h).2,mul_comm]
    rw [h₁,h₂];exact hy
  · intro j hj
    change assign i R L j ≠ 0 at hj
    unfold assign at hj
    split_ifs at hj <;> simp_all only [or_true,true_or,add_zero,ne_eq,not_true_eq_false]

end
end Unlayered.LP
