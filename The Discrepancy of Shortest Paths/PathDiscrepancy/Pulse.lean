import PathDiscrepancy.Scale

/-! Tie breaking in the undirected graph. A symmetric unit price on one edge
distinguishes any two different simple paths with a common starting point. -/
namespace PathDiscrepancy.Ordered
variable {V : Type*} [DecidableEq V]
variable {R : Type*} [Field R]

def pulse (R : Type*) [Zero R] [One R] (s t x y : V) : R :=
  if (x = s ∧ y = t) ∨ (x = t ∧ y = s) then 1 else 0

omit [Field R] in
theorem pulse_symm [Zero R] [One R] (s t x y : V) :
    pulse R s t x y = pulse R s t y x := by simp [pulse,and_comm,or_comm]

theorem pulse_away (s t : V) (p : List V) (h : s ∉ p) :
    cost (pulse R s t) p = 0 := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y b _ ih =>
    have a : x ≠ s := fun e => h (by simp [e])
    have d : y ≠ s := fun e => h (by simp [e])
    rw [cost, ih y (fun m => h (List.mem_cons_of_mem _ m))]
    simp [pulse,a,d]

theorem pulse_first (x y z : V) (b : List V) (nd : (x::y::b).Nodup) :
    cost (pulse R x z) (x::y::b) = if y = z then 1 else 0 := by
  have no := (List.nodup_cons.mp nd).1
  have ne : y ≠ x := fun e => no (by simp [e])
  rw [cost,pulse_away _ _ _ no]
  simp [pulse,ne]

theorem distinguish (R : Type*) [Field R] (x : V) (b c : List V)
    (nb : (x::b).Nodup) (nc : (x::c).Nodup) (diff : b ≠ c) :
    ∃ s t : V, cost (pulse R s t) (x::b) ≠ cost (pulse R s t) (x::c) := by
  induction b generalizing x c with
  | nil =>
    cases c with
    | nil => exact (diff rfl).elim
    | cons z c =>
      refine ⟨x,z,?_⟩
      rw [pulse_first _ _ _ _ nc]
      simp [cost]
  | cons y b ih =>
    cases c with
    | nil =>
      refine ⟨x,y,?_⟩
      rw [pulse_first _ _ _ _ nb]
      simp [cost]
    | cons z c =>
      by_cases same : z = y
      · subst z
        obtain ⟨s,t,h⟩ := ih y c nb.tail nc.tail (fun e => diff (congrArg _ e))
        exact ⟨s,t, fun eq => h (add_left_cancel eq)⟩
      · refine ⟨x,y,?_⟩
        rw [pulse_first _ _ _ _ nb,pulse_first _ _ _ _ nc]
        simp [same]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem pulse_range (s t : V) (p : List V) :
    0 ≤ cost (pulse R s t) p ∧ cost (pulse R s t) p ≤ (p.map fun _ => (1:R)).sum := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton => simp [cost]
  | cons_cons x y b _ ih =>
    have h : 0 ≤ pulse R s t x y ∧ pulse R s t x y ≤ 1 := by
      unfold pulse
      split <;> simp
    rw [cost,List.map_cons,List.sum_cons]
    exact ⟨add_nonneg h.1 (ih y).1, add_le_add h.2 (ih y).2⟩

omit [DecidableEq V] [LinearOrder R] [IsStrictOrderedRing R] in
theorem cost_add (w d : V → V → R) (p : List V) :
    cost (fun x y => w x y + d x y) p = cost w p + cost d p := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton => simp [cost]
  | cons_cons x y b _ ih =>
    change w x y + d x y + cost _ (y::b) =
      (w x y + cost w (y::b)) + (d x y + cost d (y::b))
    rw [ih y]
    ring

end PathDiscrepancy.Ordered
