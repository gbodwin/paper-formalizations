import VertexTerminals
set_option autoImplicit false
namespace Bridge.Clean.Approved
open Network Node LP
variable {P V W : Type} {G : Node P V W → Node P V W → Prop}
    {ds : List P} {n N t price k b : Nat} {x y : Node P V W}

def terminalArc (G : Node P V W → Node P V W → Prop) (ds : List P)
    (a u : Node P V W) := G a u ∧ Term ds a ∧ Term ds u

theorem terminalZero (w : Network.Walk (terminalArc G ds) x y k b) : Network.Walk G x y k b ∧ b=0 := by
  induction w with
  | nil => exact ⟨.nil _,rfl⟩
  | step h _ ih =>
    refine ⟨.step h.1 ih.1,?_⟩
    obtain ⟨_,_,rfl|rfl⟩ := h.2.1
    all_goals rw [ih.2]; rfl

/-- The product instance has a feasible nonterminal vertex cut, nontrivial
reachable demands, and a positive denominator when all are disconnected. -/
theorem cutDomains (h : Network.Gap G ds n N t price) :
    0<ds.length ∧ ∀ r∈ds, (src r : Node P V W)≠dst r ∧ reaches G [] r ∧
      ∀ k b, ¬Network.Walk (terminalArc G ds) (.src r) (.dst r) k b := by
  refine ⟨h.positive, fun r i => ⟨by simp,h.serves _ i,?_⟩⟩
  intro k b w
  obtain ⟨v,z⟩ := terminalZero w
  have := h.feasible r i k b v
  have := h.den
  omega

/-- Positive-toll vertices are disjoint from the terminals, so the
vertex loads supported there give zero weight to every terminal. -/
theorem zeroTerminal (m : Term ds x) : toll x=0 := by
  obtain ⟨_,_,rfl|rfl⟩ := m <;> rfl

variable {F : V → V → Prop} {d : V × V} {cap : V → V → Nat}

theorem dsfDomain (w : Paths.PathLP F cap b d) (p : 0<b) :
    ∃ l, Paths.Route F d.1 d.2 l ∧ Paths.Simple l d.2 := by
  obtain ⟨l,s,h,_⟩ := w
  obtain ⟨i,j⟩ := List.exists_mem_of_ne_nil l (List.length_pos_iff.mp (by omega))
  exact ⟨i,h i j⟩
end Bridge.Clean.Approved
