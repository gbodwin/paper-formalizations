import OnlineReachabilityPreservers.ReturnStartsLabel
import OnlineReachabilityPreservers.HalfSixRowScores

/-! Order constraints on a transitive triangle whose arcs can be reversed
by going to an earlier block of the same parent. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

structure Triangle (rows : Fin p → List (Fin n)) (i j a : Fin p) (x y z : Fin n) : Prop where
  ij : i ≠ j
  ai : a ≠ i
  aj : a ≠ j
  first : Before rows i x y
  last : Before rows j y z
  direct : Before rows a x z

variable (base : Support src rows 6) (sub : ∀ b, (rows b).Sublist (src b))
  (ready : Ready src rows W 2) (e : Triangle rows i j a x y z)

include e base in
theorem prior : a < j := by
  rcases lt_or_gt_of_ne e.aj with ok | bad
  · exact ok
  exact (base.free (by decide) (threeListBridge e.ij e.ai e.aj
    (base.lift e.first) (base.lift e.last) (base.lift e.direct)) bad).elim

include e base sub ready
theorem first_crosses (same : block src W i x = block src W i y) : False := by
  have back := ready.reverse sub e.first.2.1 e.first.1 e.last.2.1 (listBefore_ne e.direct) same.symm
  exact NarrowBudget.clash back base e.direct e.last (prior base e) (by decide)
    (by have := e.ij; have := e.ai; have := e.aj; simp [Fin.val_inj]; grind only)

omit sub in
theorem last_later (same : block src W j y = block src W j z) : i < j := by
  rcases lt_or_gt_of_ne e.ij with ok | bad
  · exact ok
  obtain ⟨v,b,S,walk,nd,len,on,lt,dead,avoid⟩ := ready e.last.2.1
  rw [← same] at lt
  have finish : Before src j v y :=
    ⟨on,(base.lift e.last).1,lt_of_not_ge fun l => lt.not_ge (Nat.div_le_div_right l)⟩
  have away {m : Fin p} {u : Fin n} (hit : u ∈ rows m) : m ∉ b := by
    intro mem
    rw [dead m mem] at hit
    contradiction
  let G (m : Fin p) (u : Fin n) := u = y → m < i
  have left : Guarded src G x z [a] := .cons
    ⟨base.lift e.direct,fun eq => (listBefore_ne e.last eq.symm).elim⟩ (.nil _)
  have mid : Guarded src G z v b := walk.mono (fun _ _ _ s => s) (fun _ _ m eq =>
    (avoid _ _ e.last.1 (eq ▸ m)).elim)
  have right : Guarded src G v y [j] := .cons ⟨finish,fun _ => bad⟩ (.nil _)
  have clean : ([a] ++ b ++ [j]).Nodup := by
    rw [List.append_assoc,List.singleton_append,List.nodup_cons]
    exact ⟨by simp [away e.direct.1,e.aj],List.nodup_append_comm.mpr
      (List.nodup_cons.mpr ⟨away e.last.1,nd⟩)⟩
  have off : i ∉ [a] ++ b ++ [j] := by simp [e.ij,e.ai.symm,away e.first.1]
  obtain ⟨d,le,bridge,river,early⟩ := ((left.append mid).append right).bridge
    clean off (base.lift e.first)
    (by simp only [List.length_append,List.length_singleton]; omega :
      ([a] ++ b ++ [j]).length + 1 ≤ 6)
  exact False.elim <| base.free le bridge (by rw [river]; exact early rfl)

end OnlineReachabilityPreservers.LastArc
