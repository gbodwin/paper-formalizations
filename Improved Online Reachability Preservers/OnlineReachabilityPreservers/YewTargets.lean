import OnlineReachabilityPreservers.YewCover
import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover

/-! The region cover needs one rotation of each cycle involved in a backward arrival or a return interval. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

def readAt (c : DirectedRowTriangle rows) (l : Fin 3) : Corner rows where
  x := c.vertex l
  y := c.vertex (l+1)
  z := c.vertex (l+1+1)
  i := c.row l
  j := c.row (l+1)
  k := c.row (l+1+1)
  ij := c.distinctRows.ne (by fin_cases l <;> decide)
  ik := c.distinctRows.ne (by fin_cases l <;> decide)
  jk := c.distinctRows.ne (by fin_cases l <;> decide)
  xy := c.step l
  yz := c.step (l+1)
  zx := by
    have last := c.step (l+1+1)
    rwa [show l+1+1+1 = l by fin_cases l <;> decide] at last

def Needed (c : DirectedRowTriangle rows) : Prop :=
  (∃ (v : Fin n) (t : HalfSixTerminalPattern rows v), t.cycle 2 < t.cycle 0 ∧
      DirectedRowTriangle.ofTerminalPattern t = c) ∨
  ∃ (b : Bridge (Before rows) 1) (j : Fin 3),
    b.UsesReturnInterval (c.row j) (c.vertex j) (c.vertex (j+1))

def Targets (P : Corner rows → Prop) : Prop :=
  ∀ c : DirectedRowTriangle rows, Needed c → ∃ l, P (readAt c l)

def Test (rows : Fin p → List (Fin n)) (B : ℕ) : Prop :=
  ∃ P : Corner rows → Prop, Targets P ∧ Covered P B

theorem avoid {c : DirectedRowTriangle rows} {E : Finset (Fin p × Fin n)}
    (safe : c.AvoidsDeletedIncidences E) (l : Fin 3) : Disjoint (marks (readAt c l)) E := by
  have last := safe (l+1+1)
  rw [show l+1+1+1 = l by fin_cases l <;> decide] at last
  apply disjoint_left.mpr
  intro v m
  simp only [marks,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (safe l).1
  · exact (safe l).2
  · exact (safe (l+1)).1
  · exact (safe (l+1)).2
  · exact last.1
  · exact last.2

theorem Targets.hit {P : Corner rows → Prop} (sel : Targets P) {E : Finset (Fin p × Fin n)}
    (hit : ∀ t, P t → ¬ Disjoint (marks t) E) : HalfSixIntervalTriangleIncidenceCover rows E := by
  have block (c : DirectedRowTriangle rows) (need : Needed c) : ¬ c.AvoidsDeletedIncidences E := by
    obtain ⟨l,ok⟩ := sel c need
    exact fun h => hit _ ok (avoid h l)
  exact ⟨fun v t lt pair => block _ (Or.inl ⟨v,t,lt,rfl⟩) pair.2,
    fun b c j link pair => block c (Or.inr ⟨b,j,link⟩) pair.2⟩

theorem Test.repair {B : ℕ} (test : Test rows B) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 5) :
    ∃ E : Finset (Fin p × Fin n), E.card ≤ 6*B ∧ HalfSixIntervalTriangleIncidenceCover rows E := by
  obtain ⟨P,sel,cover⟩ := test
  obtain ⟨E,size,hit⟩ := cover.erase one free
  exact ⟨E,size,sel.hit hit⟩

end OnlineReachabilityPreservers.Yew
