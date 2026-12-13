import OnlineReachabilityPreservers.DetourCycles

/-! A projected return may repeat parent rows. Extract a shortest
directed cycle before applying the distinct-row exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}

private theorem trace {a : List (Fin p)} (route : Route rows x y a) :
    ∃ f : ℕ → Fin n, f 0 = x ∧ f a.length = y ∧
      ∀ j (bound : j < a.length), Before rows a[j] (f j) (f (j+1)) := by
  induction route with
  | nil => exact ⟨fun _ => _,rfl,rfl,by simp⟩
  | @cons i x y z a step tail ih =>
    obtain ⟨f,first,last,walk⟩ := ih
    refine ⟨fun j => Nat.casesOn j x f,rfl,last,?_⟩
    rintro (_|j) bound
    · simpa [first] using step
    exact walk j (by simpa using bound)

theorem project_cycle {q : ℕ} {out : Fin q → List (Fin n)}
    (safe : NoCycle rows h) (parent : Fin q → Fin p)
    (steps : ∀ ⦃j x y⦄, Before out j x y → Before rows (parent j) x y) :
    NoCycle out h := by
  intro i x y a xy route _ _ small
  have full : Route rows x x ((i::a).map parent) := by
    have map {u v b} (r : Route out u v b) : Route rows u v (b.map parent) := by
      induction r with
      | nil => exact .nil _
      | cons step _ ih => exact .cons (steps step) ih
    exact map (.cons xy route)
  obtain ⟨f,start,stop,walk⟩ := trace full
  let b := (i::a).map parent
  obtain ⟨m,two,le,⟨c⟩⟩ := exists_directed_comparison_cycle_of_indexed_return
    (n := b.length) (fun j => f j.val) (fun j => b[j.val])
    (fun j => walk j.val j.isLt) (start.trans stop.symm) (by simp [b])
  exact (safe.directed m two (le.trans (by simpa [b]))).false c

end OnlineReachabilityPreservers.OrderedExpansion
