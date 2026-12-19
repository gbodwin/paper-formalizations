import OnlineReachabilityPreservers.WindowStripLists
import OnlineReachabilityPreservers.CyclicIntersections

/-! Two different rows in the strip meet in at most one vertex.
For opposing comparisons on two supporting rows, the signed cost
of one of those rows cannot sum to zero. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]
local notation "Before" => SourceAudit.BeforeIn
variable {i j : Row N d} {x y : Vtx N d}

theorem drop_bound (s : Step i x y) : x.1.val ≤ y.1.val+1 := by
  cases s with
  | main g l r lt => simp only [mark,spine];omega
  | aux e a b =>
    cases a <;> cases b <;> simp [side,mark]
    omega

theorem advance (s : Step i x y) (m : ¬ aux i) : x.1.val+2 ≤ y.1.val := by
  cases s with
  | main g l r lt => simp only [mark,spine];omega
  | aux => exact (m trivial).elim

theorem no_back (s : Step i x y) (t : Step j y x) : False := by
  have hi : aux i := by
    by_contra neg
    have := advance s neg
    have := drop_bound t
    omega
  have hj : aux j := by
    by_contra neg
    have := advance t neg
    have := drop_bound s
    omega
  let p := layout N d
  have total (b : Bool) : p.toll i b i x y + p.toll i b j y x = 0 := by
    have h := p.cross i b i x y s
    have f := p.cross i b j y x t
    unfold Cut.Cross at h f
    have := (h.trans f).zero (by decide)
    omega
  have first := p.neg i x y s hi
  have last : p.cost i j y x ≤ 0 := by
    by_contra! pos
    exact (p.roles _ _ _ _ t pos).2 hj
  rw [p.split _ _ _ _ s] at first
  rw [p.split _ _ _ _ t] at last
  have := total true
  have := total false
  omega

theorem no_parallel (ne : i ≠ j) (s : Before rows i x y) (t : Before rows j x y) : False := by
  have xy := listBefore_ne s
  let b : Bridge (Before rows) 0 :=
    ⟨![x,y],![j],i,by
      intro a b eq
      fin_cases a <;> fin_cases b <;> simp_all,
      by intro a b _;fin_cases a;fin_cases b;rfl,by intro k;fin_cases k;exact ne,
      s,by intro k;fin_cases k;exact t⟩
  exact (lists_full N d (by decide : 0+2 ≤ 6)).false b

theorem linear (ne : i ≠ j) (xi : x ∈ rows i) (xj : x ∈ rows j)
    (yi : y ∈ rows i) (yj : y ∈ rows j) : x = y := by
  by_contra diff
  rcases listBefore_total xi yi diff with a|a <;>
    rcases listBefore_total xj yj diff with b|b
  · exact no_parallel ne a b
  · exact no_back (as_step _ _ _ a) (as_step _ _ _ b)
  · exact no_back (as_step _ _ _ a) (as_step _ _ _ b)
  exact no_parallel ne a b

end OnlineReachabilityPreservers.WindowStrip.Layout
