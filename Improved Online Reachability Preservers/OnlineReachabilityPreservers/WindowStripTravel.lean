import OnlineReachabilityPreservers.WindowStripMotion

/-! A short walk between two vertices at the same position cannot
change the far coordinate of a terminal color. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]
variable {x y z : Vtx N d} {k : ℕ} {j : Fin (Dim N)}

inductive StripWalk : ℕ → Vtx N d → Vtx N d → Prop
  | nil (x : Vtx N d) : StripWalk 0 x x
  | next {k : ℕ} {x y z : Vtx N d} {i : Row N d} (prev : StripWalk k x y) (step : Step i y z) : StripWalk (k+1) x z

theorem StripWalk.drop (w : StripWalk k x y) : x.1.val ≤ y.1.val+k := by
  induction w with
  | nil => exact le_rfl
  | next prev step ih => have := drop_bound step;omega

theorem StripWalk.moves (w : StripWalk k x y) (far :
    ∀ v : Place N, x.1.val ≤ v.val+k → v.val ≤ y.1.val+k → Away j v) :
    Motion j (8*k) (rep x) (rep y) := by
  induction w with
  | nil => exact Motion.identity j _
  | @next k a b c i prev step ih =>
    have d₁ := prev.drop
    have d₂ := drop_bound step
    have earlier := ih (fun v l r => far v (by omega) (by omega))
    rw [Nat.mul_succ]
    exact earlier.trans (motion step (far b.1 (by omega) (by omega)) (far c.1 (by omega) (by omega)))

def level (a : Fin (N+1)) := (node (spine a)).lo

theorem level_val (a : Fin (N+1)) : (level a).val = 3*a.val := by
  simp only [level,node,spine]
  omega

theorem spine_hi (a : Fin (N+1)) : (node (spine a)).hi = level a := by
  apply Fin.ext
  rw [level_val]
  simp only [node,spine]
  omega

omit [NeZero d] in
theorem mark_spine (a : Fin (N+1)) (g : Copy N d) :
    rep (mark (spine a) g) = clear (level a) g := by
  simp only [rep,mark,Band.project,spine_hi]
  exact clear_fixed (axis_clear (level a) g)

theorem StripWalk.unique {a b : Fin (N+1)} {g h : Copy N d} (short : k ≤ 4)
    (far : a.val+6 ≤ b.val ∨ b.val+6 ≤ a.val)
    (w : StripWalk k (mark (spine a) g) (mark (spine a) h))
    (link : Linked (level a) (level b) (rep (mark (spine a) g)) (rep (mark (spine a) h))) :
    mark (spine a) g = mark (spine a) h := by
  have ne : level a ≠ level b := by
    intro e
    have e' := congrArg Fin.val e
    rw [level_val,level_val] at e'
    omega
  have go : ∀ v : Place N, (spine a).val ≤ v.val + k → v.val ≤ (spine a).val + k →
      Away (level b) v := by
    intro v l r
    simp only [Away,level_val,spine] at l r ⊢
    omega
  obtain ⟨u,len,off,path⟩ := w.moves go
  obtain ⟨p,eq⟩ := link.localize ne u (by omega) off path
  have rest := congrArg (clear (level a)) eq
  simp only [clear_move,mark_spine,clear_fixed (axis_clear _ _)] at rest
  have back (t : Copy N d) : mark (spine a) (clear (level a) t) = mark (spine a) t := by
    unfold mark clear level
    rw [Band.project_lo]
  exact (back g).symm.trans ((congrArg (mark (spine a)) rest).trans (back h))

end OnlineReachabilityPreservers.WindowStrip.Layout
