import OnlineReachabilityPreservers.SpanTrace

/-! Convert an off-row route into a competing walk, allowing repeated labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span
open Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)} {a : List (Fin p)} {i : Fin p} {x y : Fin n}

theorem walk (r : Route rows x y a) (off : i ∉ a) :
    Nonempty (OtherRowWalk rows i x y a.length) := by
  induction r with
  | nil x => exact ⟨fun _ => x,fun _ => i,rfl,rfl,by simp⟩
  | @cons j u v z b step _ ih =>
    simp only [List.mem_cons,not_or] at off
    obtain ⟨ne,avoid⟩ := off
    obtain ⟨w⟩ := ih avoid
    refine ⟨fun q => Nat.casesOn q u w.vertex,fun q => Nat.casesOn q j w.row,rfl,w.last,?_⟩
    intro q hq
    cases q with
    | zero =>
      change j ≠ i ∧ Before rows j u (w.vertex 0)
      rw [w.first]
      exact ⟨Ne.symm ne,step⟩
    | succ q => exact w.step q (by simpa using hq)

theorem clash (h : Clean rows k) (xy : Before rows i x y)
    (r : Route rows x y a) (off : i ∉ a) (len : a.length ≤ 6) : False := by
  have seven : BridgeFree (Before rows) 7 := fun _ le => h.free (le.trans h.low)
  exact (h.safe.noWalkSeven h.unique seven (by omega) xy).false (walk r off).some

end OnlineReachabilityPreservers.Span
