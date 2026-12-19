import OnlineReachabilityPreservers.RankWindowRows

/-! All six types of comparison in the construction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan
open Finset
variable {g : Plan} {i : g.I} {x y : g.V}

abbrev Step (g : Plan) := SourceAudit.BeforeIn g.rows

theorem pair {a b : g.V} (row : g.rows i = [a,b]) (ne : a ≠ b) :
    g.Step i x y ↔ x = a ∧ y = b := by
  constructor
  · intro h
    have diff := listBefore_ne h
    obtain ⟨hx,hy,e⟩ := h
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · contradiction
    · exact ⟨rfl,rfl⟩
    · simp [row] at e
    · contradiction
  · rintro ⟨rfl,rfl⟩
    simp [Step,SourceAudit.BeforeIn,row,ne]

theorem main_step : g.Step g.main x y ↔ x.val < y.val ∧ y.val < g.N := by
  constructor
  · rintro ⟨a,b,h⟩
    rw [g.rank a,g.rank b] at h
    exact ⟨h,(g.on_spine y).mp b⟩
  · rintro ⟨a,b⟩
    have on := (g.on_spine x).mpr (a.trans b)
    have on' := (g.on_spine y).mpr b
    exact ⟨on,on',by rw [g.rank on,g.rank on'];exact a⟩

theorem left_step (j : Fin g.t) :
    g.Step (g.left j) x y ↔ x = g.low j ∧ y = g.sink j :=
  pair (g.left_row j) (by
    have := g.far j
    intro e
    have : g.a j = g.N+j.val := congrArg Fin.val e
    unfold N at this
    omega)

theorem right_step (j : Fin g.t) :
    g.Step (g.right j) x y ↔ x = g.high j ∧ y = g.sink j :=
  pair (g.right_row j) (by
    intro e
    have : g.m+j.val = g.N+j.val := congrArg Fin.val e
    unfold N at this
    omega)

theorem out_step (j : Fin g.t) :
    g.Step (g.out j) x y ↔ x = g.high j ∧ y = g.mid j :=
  pair (g.out_row j) (by
    intro e
    have : g.m+j.val = g.N+g.t+j.val := congrArg Fin.val e
    unfold N at this
    omega)

theorem back_step (j : Fin g.t) :
    g.Step (g.back j) x y ↔ x = g.mid j ∧ y = g.prev j :=
  pair (g.back_row j) (by
    intro e
    have : g.N+g.t+j.val = g.m+j.val-1 := congrArg Fin.val e
    unfold N at this
    omega)

theorem shape (e : g.Step i x y) :
    (i.val = 4*g.t ∧ x.val < y.val ∧ y.val < g.N) ∨
    (i.val = 4*g.t+1 ∧ g.N+2*g.t ≤ x.val ∧ g.N+2*g.t ≤ y.val) ∨
    ∃ j : Fin g.t, g.a j + 6 ≤ g.m+j.val ∧
      ((i.val = j.val ∧ x.val = g.a j ∧ y.val = g.N+j.val) ∨
       (i.val = g.t+j.val ∧ x.val = g.m+j.val ∧ y.val = g.N+j.val) ∨
       (i.val = 2*g.t+j.val ∧ x.val = g.m+j.val ∧ y.val = g.N+g.t+j.val) ∨
       (i.val = 3*g.t+j.val ∧ x.val = g.N+g.t+j.val ∧ y.val = g.m+j.val-1)) := by
  rcases g.cases_row i with rfl|rfl|⟨j,rfl|rfl|rfl|rfl⟩
  · exact .inl ⟨rfl,main_step.mp e⟩
  · exact .inr (.inl ⟨rfl,g.on_extra e.1,g.on_extra e.2.1⟩)
  · obtain ⟨rfl,rfl⟩ := (left_step j).mp e
    exact .inr (.inr ⟨j,g.far j,.inl ⟨rfl,rfl,rfl⟩⟩)
  · obtain ⟨rfl,rfl⟩ := (right_step j).mp e
    exact .inr (.inr ⟨j,g.far j,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩)
  · obtain ⟨rfl,rfl⟩ := (out_step j).mp e
    exact .inr (.inr ⟨j,g.far j,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))⟩)
  · obtain ⟨rfl,rfl⟩ := (back_step j).mp e
    exact .inr (.inr ⟨j,g.far j,.inr (.inr (.inr ⟨rfl,rfl,rfl⟩))⟩)

end OnlineReachabilityPreservers.RankWindows.Plan
