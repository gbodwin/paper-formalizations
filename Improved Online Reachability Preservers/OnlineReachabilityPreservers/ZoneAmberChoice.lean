import OnlineReachabilityPreservers.ZinniaSingle

/-! Select an earliest start among the corners allowed at each incidence. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
def Here (t : Corner rows) (q : Place n p) := t.i = q.1 ∧ t.y = q.2

def Earlier (t r : Corner rows) :=
  (rows t.i).idxOf t.x ≤ (rows r.i).idxOf r.x

theorem least (P : Corner rows → Prop) (hit : ∃ r, P r) :
    ∃ t, P t ∧ ∀ r, P r → Earlier t r := by
  let Q (l : ℕ) := ∃ r, P r ∧ (rows r.i).idxOf r.x = l
  have ex : ∃ l, Q l := by
    obtain ⟨r,h⟩ := hit
    exact ⟨_,r,h,rfl⟩
  obtain ⟨t,ok,eq⟩ := Nat.find_spec ex
  exact ⟨t,ok,fun r h => eq.le.trans (Nat.find_min' ex ⟨r,h,rfl⟩)⟩

theorem Earlier.step {t r : Corner rows} {u : Fin n}
    (le : Earlier t r) (i : t.i = r.i) (y : t.y = r.y) (s : Step r u) :
    Step t u := by
  have on := t.xy.1
  have su := s.right.1
  have first : (rows r.i).idxOf r.x ≤ (rows r.i).idxOf u := by
    rcases s.left with e | h
    · rw [e]
    exact h.2.2.le
  have fit : (rows t.i).idxOf t.x ≤ (rows r.i).idxOf u := le.trans first
  rw [← i] at fit su
  refine ⟨?_,by rw [i,y]; exact s.right⟩
  rcases fit.eq_or_lt with e|l
  · exact Or.inl ((List.idxOf_inj on).mp e)
  exact Or.inr ⟨on,su,l⟩

def Protect (r : Corner rows) (b : Fin p) :=
  ∀ d : Fin p, ∃ t : Corner rows,
    t.i = r.i ∧ t.y = r.y ∧ Earlier t r ∧ t.j ≠ b ∧ t.k ≠ d

end OnlineReachabilityPreservers.Amber
