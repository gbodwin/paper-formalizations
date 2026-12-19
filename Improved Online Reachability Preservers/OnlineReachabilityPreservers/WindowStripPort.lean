import OnlineReachabilityPreservers.WindowStripTravel

/-! Each terminal type specifies two distant positions. There is
one path to a terminal for each vertex at each of those positions. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Layout
variable {N t d : ℕ}

structure Pattern (N t : ℕ) where
  place : Fin t → Bool → Fin (N+1)
  far : ∀ j, (place j false).val + 6 ≤ (place j true).val

namespace Pattern
variable (p : Pattern N t) [NeZero d] [Nontrivial (ZMod d)]

abbrev Port (d : ℕ) [Nontrivial (ZMod d)] :=
  Σ j : Fin t, Σ b : Bool, (node (spine (p.place j b))).Fiber d

def start (e : p.Port d) : Vtx N d := ⟨spine (p.place e.1 e.2.1),e.2.2⟩

def port (j : Fin t) (s : Bool) (g : Copy N d) : p.Port d :=
  ⟨j,s,(node (spine (p.place j s))).project g⟩

def color (j : Fin t) (g : Copy N d) :=
  terminal (level (p.place j false)) (level (p.place j true)) g

abbrev Target (N t d : ℕ) := Fin t × Set (Copy N d)

def finish (e : p.Port d) : Target N t d := (e.1,p.color e.1 (rep (p.start e)))

omit [NeZero d] in
theorem start_eq (e : p.Port d) :
    p.start e = mark (spine (p.place e.1 e.2.1)) (rep (p.start e)) := by
  unfold start mark rep
  simp only [Band.fixed]

omit [NeZero d] in
theorem port_fst (j : Fin t) (s : Bool) (g : Copy N d) :
    p.start (p.port j s g) = mark (spine (p.place j s)) g := rfl

omit [NeZero d] in
theorem port_snd (j : Fin t) (s : Bool) (g : Copy N d) :
    p.finish (p.port j s g) = (j,p.color j g) := by
  unfold finish
  rw [port_fst,mark_spine]
  change (j,p.color j _) = _
  unfold color clear
  cases s
  · exact congrArg (Prod.mk j) (terminal_low _ _ _ _).symm
  exact congrArg (Prod.mk j) (terminal_high _ _ _ _).symm

omit [NeZero d] in
theorem identify {e f : p.Port d} (same : e.1 = f.1)
    (b : e.2.1 = f.2.1) (v : p.start e = p.start f) : e = f := by
  obtain ⟨j,s,y⟩ := e
  obtain ⟨k,u,z⟩ := f
  change j = k at same
  change s = u at b
  subst k u
  have eq : y = z := by simpa only [start,Sigma.mk.injEq,heq_eq_eq,true_and] using v
  rw [eq]

theorem end_route {e f : p.Port d} {k : ℕ} (short : k ≤ 4)
    (path : StripWalk k (p.start e) (p.start f)) (sink : p.finish e = p.finish f)
    (order : f.2.1 ≤ e.2.1) : e = f := by
  obtain ⟨j,s,y⟩ := e
  obtain ⟨l,u,z⟩ := f
  change u ≤ s at order
  have eq : j = l := congrArg Prod.fst sink
  subst l
  have far := p.far j
  have su : s = u := by
    have drop := path.drop
    simp only [start,spine] at drop
    cases s <;> cases u
    · rfl
    · exact (show ¬ (true ≤ false) by decide) order |>.elim
    · omega
    rfl
  subst u
  refine p.identify rfl rfl ?_
  let e : p.Port d := ⟨j,s,y⟩
  let f : p.Port d := ⟨j,s,z⟩
  have link := terminal_eq.mp (show p.color j (rep (p.start e)) =
      p.color j (rep (p.start f)) from congrArg Prod.snd sink)
  change StripWalk _ (p.start e) (p.start f) at path
  rw [p.start_eq e,p.start_eq f] at path ⊢
  change StripWalk k (mark (spine (p.place j s)) _) (mark (spine (p.place j s)) _) at path
  have use := fun (a : Fin (N+1)) (w : (p.place j s).val+6 ≤ a.val ∨
      a.val+6 ≤ (p.place j s).val) (h : Linked (level (p.place j s)) (level a)
      (rep (p.start e)) (rep (p.start f))) =>
    StripWalk.unique short w path (by
      simpa only [show mark (spine (p.place j s)) (rep (p.start e)) = p.start e from (p.start_eq e).symm,
        show mark (spine (p.place j s)) (rep (p.start f)) = p.start f from (p.start_eq f).symm] using h)
  cases s
  · exact use (p.place j true) (.inl far) link.1
  exact use (p.place j false) (.inr far) link.2

end Pattern
end OnlineReachabilityPreservers.WindowStrip
