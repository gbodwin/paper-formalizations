import OnlineReachabilityPreservers.LastArcBlocks
/-! The position of the reserved landing separates successive
exposed triangles on one path with the same direct path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}

/-- A return of length at most two to a strictly earlier position, with
both auxiliary paths and intermediate landings removed by the selection. -/
structure Window (src rows : Fin p → List (Fin n)) (i : Fin p) (y m : Fin n) : Prop where
  center : y ∈ rows i
  back : Before src i m y
  away : m ∉ rows i
  route : ∃ b : List (Fin p),
    Guarded src (fun _ z => ∀ a, z ∉ rows a) y m b ∧ b.Nodup ∧ b.length ≤ 2 ∧
    ∀ j ∈ b, rows j = []

/-- The same landing works against every retained vertex in the
suffix beginning just after the landing. -/
theorem Window.reverse (h : Window src rows i u m)
    (target : v ∈ rows a) (late : Before src i m y) (ne : y ≠ v) :
    Trail src rows rows v u y [0,i.val+2] 3 := by
  obtain ⟨ls,walk,nd,len,off⟩ := h.route
  have left : Trail src rows rows v u m [0] 2 := by
    intro _
    refine ⟨_,walk.mono (fun {_ _ _} e => e) ?_,nd,len,?_⟩
    · intro j z unseen eq
      subst z
      exact unseen a target
    intro j mem
    simp [code,off j mem]
  have right : Trail src rows rows v m y [i.val+2] 1 := by
    intro _
    exact ⟨_,.cons ⟨late,ne⟩ (.nil _),by simp,le_rfl,by simp [active (mid := rows) h.center]⟩
  exact left.join right

theorem unseen_last {ls : List (Fin p)}
    (r : Guarded src (fun _ z => ∀ a, z ∉ rows a) u m ls) :
    u = m ∨ ∀ a, m ∉ rows a := by
  induction r with
  | nil => exact .inl rfl
  | cons step _ ih =>
    apply Or.inr
    rcases ih with rfl|ok
    · exact step.2
    exact ok

theorem windows (supply : Ready src rows W 2) (sub : ∀ i, (rows i).Sublist (src i))
    (on : y ∈ rows i) : ∃ m, Window src rows i y m ∧ block src W i m < block src W i y := by
  obtain ⟨m,ls,S,r,nd,len,mem,lt,dead,absent⟩ := supply on
  have walk : Guarded src (fun _ z => ∀ a, z ∉ rows a) y m ls :=
    r.mono (fun {_ _ _} h => h) fun _ z h a late => absent a z late h
  have step : Before src i m y :=
    ⟨mem,(sub i).subset on,lt_of_not_ge fun h => lt.not_ge (Nat.div_le_div_right h)⟩
  have notin := (unseen_last walk).resolve_left (listBefore_ne step).symm
  exact ⟨m,⟨on,step,notin i,ls,walk,nd,len,dead⟩,lt⟩

variable (base : Support src rows 6)
  (s : Exposed src rows W i j a x y z) (r : Exposed src rows W i c a w u v)
include base s r in
theorem window_conflict (h : Window src rows i u m)
    (reach : Before src i m y) (diff : j ≠ c)
    (order : (z = v ∧ j < c) ∨ Before rows a z v) : False := by
  have ij := s.1.1.ij
  have ic := r.1.1.ij
  have ai := s.1.1.ai
  have ja := s.1.1.aj
  have ca := r.1.1.aj
  have yv : y ≠ v := by
    rintro rfl
    have eq := base.one ic s.1.1.first.2.1 r.1.1.last.2.1 r.1.1.first.2.1 r.1.1.last.1
    exact listBefore_ne r.1.1.last eq.symm
  have back := h.reverse r.1.1.last.2.1 reach yv
  rcases order with ⟨rfl,early⟩|zv
  · exact NarrowBudget.clash back base s.1.1.last r.1.1.last early
      (by decide) (by simp [Fin.val_inj]; grind only)
  exact NarrowBudget.clash (back.join (base.go s.1.1.last (listBefore_ne zv))) base
    zv r.1.1.last r.1.2.2 (by decide) (by simp [Fin.val_inj]; grind only)

include base s r in
/-- Two triangles with the same first and direct labels agree in all
their data if the two reserved intervals overlap. -/
theorem recover (hy : Window src rows i y t) (hu : Window src rows i u m)
    (left : Before src i t u) (right : Before src i m y) :
    x = w ∧ y = u ∧ j = c ∧ z = v := by
  have mid : j = c := by
    by_contra diff
    by_cases zv : z = v
    · rcases lt_or_gt_of_ne diff with lt|lt
      · exact window_conflict base s r hu right diff (.inl ⟨zv,lt⟩)
      exact window_conflict base r s hy left (Ne.symm diff) (.inl ⟨zv.symm,lt⟩)
    rcases listBefore_total (paths := rows) s.1.1.direct.2.1 r.1.1.direct.2.1 zv with e|e
    · exact window_conflict base s r hu right diff (.inr e)
    exact window_conflict base r s hy left (Ne.symm diff) (.inr e)
  subst c
  exact ⟨base.one s.1.1.ai s.1.1.direct.1 s.1.1.first.1 r.1.1.direct.1 r.1.1.first.1,
    base.one s.1.1.ij hy.center s.1.1.last.1 hu.center r.1.1.last.1, rfl,
    base.one s.1.1.aj s.1.1.direct.2.1 s.1.1.last.2.1 r.1.1.direct.2.1 r.1.1.last.2.1⟩

end OnlineReachabilityPreservers.LastArc
