import OnlineReachabilityPreservers.WindowStripSteps

/-! At a supporting row the net charge at a single incidence is
nonzero only for that row and the boundary facing that incidence. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

theorem eval_side (e : Support N d) (b : Bool) (k : Place N) (g : Copy N d) :
    (cutAt e b).side (pos e.1 k) g = if e.1.val < k.val then weight e b g else 0 := by
  have ord : (arm e.1).lo.val ≤ (arm e.1).hi.val := by simp [arm]
  have le : (arm e.1).lo.val ≤ (boundary e.1 b).val := by cases b <;> simp [boundary,ord]
  have ge : (boundary e.1 b).val ≤ (arm e.1).hi.val := by cases b <;> simp [boundary,ord]
  by_cases x : e.1.val < k.val
  · have y := ge.trans_lt (pos_gt x)
    simp [Cut.side,cutAt,x,y]
  have y := (pos_le (le_of_not_gt x)).trans le
  simp [Cut.side,cutAt,x,y.not_gt]

theorem eval_center (e : Support N d) (b : Bool) (j : Edge N) (g : Copy N d) :
    (cutAt e b).side (arm j).hi.val g =
      if e.1.val < j.val ∨ e.1 = j ∧ b = false then weight e b g else 0 := by
  have eq : (boundary e.1 b).val < (arm j).hi.val ↔
      e.1.val < j.val ∨ e.1 = j ∧ b = false := by
    cases b <;> simp [boundary,arm,Fin.ext_iff] <;> omega
  simp only [cutAt,Cut.side,eq]

theorem delta (e a : Support N d) (b s : Bool) (g : Copy N d) (on : line a.1 g = a) :
    (cutAt e b).side (pos e.1 (side a.1 s)) g -
      (cutAt e b).side (arm a.1).hi.val g =
      if a = e then part e.1 b (mark (side a.1 s) g) else 0 := by
  rw [eval_side,eval_center]
  by_cases same : a = e
  · subst a
    rw [part_side]
    cases b <;> cases s <;> simp [side,weight,on,signRank,rank]
  rw [ite_eq_right same]
  by_cases idx : a.1 = e.1
  · have ne : line e.1 g ≠ e := by rw [← idx,on];exact same
    simp [weight,ne]
  have eq : e.1.val < (side a.1 s).val ↔
      e.1.val < a.1.val ∨ e.1 = a.1 ∧ b = false := by
    have ne : a.1.val ≠ e.1.val := fun h => idx (Fin.ext h)
    have rev : e.1 ≠ a.1 := fun h => idx h.symm
    cases s <;> simp [side,rev]
    omega
  simp only [eq,sub_self]

theorem crossing (e : Support N d) (b : Bool) (i : Row N d) (x y : Vtx N d)
    (h : Step i x y) :
    (cutAt e b).Cross (fun v => pos e.1 v.1) rep x y (fee e b i x y) := by
  cases h with
  | main g u v lt =>
    apply Cut.straight ((node _).pay (atPos _ _) _ g) ((node _).pay (atPos _ _) _ g)
    simp only [eval_side,fee,crosses,mark,spine]
    split_ifs <;> omega
  | aux a s t g h l r lt =>
    have inside : (arm a.1).project g = (arm a.1).project h := line_same.mp (l.trans r.symm)
    apply Cut.across ((node _).pay (atPos _ _) _ g) ((node _).pay (atPos _ _) _ h)
      ((arm a.1).through (atArm _) _ inside)
    have one := delta e a b s g l
    have two := delta e a b t h r
    simp only [mark,fee] at one two ⊢
    split_ifs at * <;> omega

end OnlineReachabilityPreservers.WindowStrip.Layout
