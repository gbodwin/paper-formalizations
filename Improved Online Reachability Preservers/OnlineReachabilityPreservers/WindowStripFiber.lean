import OnlineReachabilityPreservers.WindowStripAxes

/-! Representatives of the one- and two-level orbits. A pair of
disjoint level sets recovers the original label. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
variable {n d : ℕ}

structure Band (n : ℕ) where
  lo : Fin n
  hi : Fin n
  close : ¬ Apart lo hi

namespace Band
variable (b : Band n) [Nontrivial (ZMod d)]
def Fiber (d : ℕ) [Nontrivial (ZMod d)] :=
  {g : Tag n d // axis b.lo g = 0 ∧ axis b.hi g = 0}

def project (g : Tag n d) : b.Fiber d :=
  ⟨clear b.lo (clear b.hi g),axis_clear ..,by
    by_cases e : b.hi = b.lo
    · rw [e,axis_clear]
    rw [axis_other e,axis_clear]⟩

theorem fixed (x : b.Fiber d) : b.project x.val = x := by
  apply Subtype.ext
  change clear _ (clear _ x.val) = x.val
  rw [clear_fixed x.property.2,clear_fixed x.property.1]

@[simp] theorem project_hi (a : ZMod d) (g : Tag n d) :
    b.project (shift 64 b.hi a * g) = b.project g := by
  apply Subtype.ext
  simp only [project,clear_move]

@[simp] theorem project_lo (a : ZMod d) (g : Tag n d) :
    b.project (shift 64 b.lo a * g) = b.project g := by
  by_cases e : b.hi = b.lo
  · rw [← e,project_hi]
  apply Subtype.ext
  simp only [project,clear_other (show ¬ Apart b.hi b.lo from fun h => b.close h.symm) e,clear_move]

theorem axes (g : Tag n d) {i : Fin n} (l : i ≠ b.lo) (r : i ≠ b.hi) :
    axis i (b.project g).val = axis i g := by
  simp only [project,axis_other l,axis_other r]

theorem same {g h : Tag n d} (proj : b.project g = b.project h)
    (l : axis b.lo g = axis b.lo h) (r : axis b.hi g = axis b.hi h) : g = h := by
  have aux : axis b.lo (clear b.hi g) = axis b.lo (clear b.hi h) := by
    by_cases e : b.lo = b.hi
    · rw [e,axis_clear,axis_clear]
    rw [axis_other e,axis_other e,l]
  have inside := congrArg (fun x => shift 64 b.lo (axis b.lo (clear b.hi g)) * x.val) proj
  change shift 64 b.lo (axis b.lo (clear b.hi g)) * clear _ (clear _ g) =
    shift 64 b.lo (axis b.lo (clear b.hi g)) * clear _ (clear _ h) at inside
  rw [restore,aux,restore] at inside
  exact (restore b.hi g).symm.trans (by rw [r,inside,restore])

def Separate (a : Band n) :=
  b.lo ≠ a.lo ∧ b.lo ≠ a.hi ∧ b.hi ≠ a.lo ∧ b.hi ≠ a.hi

theorem recover {a : Band n} {g h : Tag n d} (sep : b.Separate a)
    (e : b.project g = b.project h) (f : a.project g = a.project h) : g = h := by
  obtain ⟨i,j,k,l⟩ := sep
  apply b.same e
  · rw [← a.axes g i j,← a.axes h i j,f]
  rw [← a.axes g k l,← a.axes h k l,f]

def AtLevel (k : ℕ) := Touch k b.lo ∧ Touch k b.hi

theorem pay {k : ℕ} (loc : b.AtLevel k) (cut : Cut n 64 d) (g : Tag n d) :
    cut.Paid k (b.project g).val g 2 := by
  let u := clear b.hi g
  have p := cut.paid loc.1 (axis b.lo u) (clear b.lo u)
  have q := cut.paid loc.2 (axis b.hi g) u
  rw [restore] at p
  unfold u at q
  rw [restore] at q
  exact p.trans q

theorem through {k : ℕ} (loc : b.AtLevel k) (cut : Cut n 64 d)
    {g h : Tag n d} (eq : b.project g = b.project h) : cut.Paid k g h 2 := by
  let p := (b.project g).val
  let c (x : Tag n d) := axis b.lo (clear b.hi x)
  have get (x : Tag n d) : shift 64 b.hi (axis b.hi x) *
      (shift 64 b.lo (c x) * (b.project x).val) = x := by
    simp only [project,c,restore]
  let u := shift 64 b.hi (axis b.hi h - axis b.hi g) * g
  have e : shift 64 b.lo (c h - c g) * u = h := by
    have a : u = shift 64 b.hi (axis b.hi h) * (shift 64 b.lo (c g) * p) := by
      unfold u p
      rw [sub_eq_add_neg,shift_add,mul_assoc]
      simp only [project,c,restore]
      rfl
    rw [a,← mul_assoc,commute b.close,mul_assoc,← mul_assoc (shift 64 b.lo _),
      ← shift_add,sub_add_cancel]
    unfold p
    rw [eq,get]
  have h₁ := cut.paid loc.2 (axis b.hi h - axis b.hi g) g
  have h₂ := cut.paid loc.1 (c h - c g) u
  rw [e] at h₂
  exact h₁.trans h₂

end Band
end OnlineReachabilityPreservers.WindowStrip
