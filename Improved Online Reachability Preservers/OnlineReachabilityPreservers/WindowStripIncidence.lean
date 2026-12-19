import OnlineReachabilityPreservers.WindowStripLevels

/-! Positions in each supporting row. Two labels which agree on
an arm specify the same incident vertex on one side exactly when
their coordinates at the opposite edge agree. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

abbrev Copy (N d : ℕ) := Tag (Dim N) d
abbrev Vtx (N d : ℕ) [Nontrivial (ZMod d)] :=
  Σ k : Place N, (node k).Fiber d
abbrev Support (N d : ℕ) [Nontrivial (ZMod d)] :=
  Σ j : Edge N, (arm j).Fiber d
abbrev Row (N d : ℕ) [Nontrivial (ZMod d)] := Copy N d ⊕ Support N d

def num : ZMod d ≃ Fin d := Fintype.equivFinOfCardEq (ZMod.card d)

def mark (k : Place N) (g : Copy N d) : Vtx N d := ⟨k,(node k).project g⟩
def line (j : Edge N) (g : Copy N d) : Support N d := ⟨j,(arm j).project g⟩

def coord (j : Edge N) (s : Bool) : Fin (Dim N) :=
  if s then (arm j).lo else (arm j).hi

def entry (j : Edge N) (s : Bool) (g : Copy N d) : Fin d := num (axis (coord j s) g)

def rep (x : Vtx N d) : Copy N d := x.2.val

omit [NeZero d] in
theorem line_same {j : Edge N} {g h : Copy N d} :
    line j g = line j h ↔ (arm j).project g = (arm j).project h := by
  simp [line]

theorem extract (j : Edge N) (s : Bool) (g : Copy N d) :
    entry j s (rep (mark (side j s) g)) = entry j s g := by
  unfold rep mark entry
  cases s
  · exact congrArg num ((node _).axes g (left_free j).1 (left_free j).2)
  exact congrArg num ((node _).axes g (right_free j).1 (right_free j).2)

theorem line_inj {j : Edge N} {g h : Copy N d} (eq : line j g = line j h)
    (l : entry j false g = entry j false h) (r : entry j true g = entry j true h) :
    g = h :=
  (arm j).same (line_same.mp eq) (num.injective r) (num.injective l)

theorem same_vertex {j : Edge N} {g h : Copy N d} (eq : line j g = line j h)
    (s : Bool) (e : entry j s g = entry j s h) :
    mark (side j s) g = mark (side j s) h := by
  let b := arm j
  let i := if s then b.hi else b.lo
  let a := axis i g - axis i h
  have adj : g = shift 64 i a * h := by
    apply (arm j).same
    · cases s <;> simp [i,b,line_same.mp eq]
    · cases s
      · simp [i,a,b,axis_move]
      simpa [i,a,b,axis_move,arm_ne j] using
        (show axis (arm j).lo g = axis (arm j).lo h from num.injective e)
    · cases s
      · simpa [i,a,b,axis_move,(arm_ne j).symm] using
          (show axis (arm j).hi g = axis (arm j).hi h from num.injective e)
      simp [i,a,b,axis_move]
  have stay : (node (side j s)).project (shift 64 i a * h) = (node (side j s)).project h := by
    cases s
    · exact (node _).project_hi a _
    have r : i = (node (side j true)).lo := (common_right j).symm
    rw [r,Band.project_lo]
  exact congrArg (fun f => (⟨side j s,f⟩ : Vtx N d))
    ((congrArg (node (side j s)).project adj).trans stay)

def via (e : Support N d) (s : Bool) (u : Fin d) : Copy N d :=
  shift 64 (coord e.1 s) (num.symm u) * e.2.val

theorem via_line (e : Support N d) (s : Bool) (u : Fin d) :
    line e.1 (via e s u) = e := by
  obtain ⟨j,v⟩ := e
  cases s <;> simp [line,via,coord,Band.fixed]

theorem via_entry (e : Support N d) (s : Bool) (u : Fin d) :
    entry e.1 s (via e s u) = u := by
  have h : axis (coord e.1 s) e.2.val = 0 := by
    cases s
    · exact e.2.property.2
    exact e.2.property.1
  simp [entry,via,axis_move,h]

def endpoint (e : Support N d) (s : Bool) (u : Fin d) : Vtx N d :=
  mark (side e.1 s) (via e s u)

theorem endpoint_entry (j : Edge N) (s : Bool) (g : Copy N d) :
    endpoint (line j g) s (entry j s g) = mark (side j s) g :=
  same_vertex (via_line _ _ _) s (via_entry _ _ _)

end OnlineReachabilityPreservers.WindowStrip.Layout
