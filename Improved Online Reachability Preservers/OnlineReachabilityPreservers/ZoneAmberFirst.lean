import OnlineReachabilityPreservers.ZoneAmberKeys

/-! Order two-step routes by increasing final row, then by decreasing position of the middle vertex on that row. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
def First (rows : Fin p → List (Fin n)) (i b : Fin p) (u y v : Fin n) :=
  (¬ ∃ a, Before rows a u v) ∧
  ∀ a d w, Before rows a u w → Before rows d w v →
    b < d ∨ (b = d ∧ (Before rows b w y ∨ (w = y ∧ a = i)))

variable {r : Corner rows} {u v : Fin n} {b : Fin p}

theorem Protect.witness (h : Protect r b) (s : Step r u)
    (off : r.i ≠ b) (exit : Before rows b r.y v) (d : Fin p) :
    ∃ t : Corner rows, Step t u ∧ Mixed t b v ∧ t.y = r.y ∧ t.k ≠ d := by
  obtain ⟨t,i,y,le,ne,k⟩ := h d
  exact ⟨t,le.step i y s,⟨i ▸ off,ne,y ▸ exit⟩,y,k⟩

theorem Protect.first (h : Protect r b) (s : Step r u)
    (off : r.i ≠ b) (exit : Before rows b r.y v)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    First rows r.i b u r.y v := by
  have miss : ¬ ∃ a, Before rows a u v := by
    obtain ⟨t,l,m,_⟩ := h.witness s off exit b
    rintro ⟨a,e⟩
    exact forward l m one (five free) e
  refine ⟨miss,?_⟩
  intro a d w f g
  obtain ⟨t,l,m,y,k⟩ := h.witness s off exit d
  by_cases eq : w = r.y
  · subst w
    exact Or.inr ⟨same_row one exit g.1 g.2.1,Or.inr ⟨rfl,same_row one f s.right.1 s.right.2.1⟩⟩
  have ad : a ≠ d := fun e => miss ⟨d,join (e ▸ f) g⟩
  rcases lt_trichotomy b d with lt|e|lt
  · exact Or.inl lt
  · subst d
    rcases listBefore_total (paths := rows) (i := b) g.1 exit.1 eq with e|e
    · exact Or.inr ⟨rfl,Or.inl e⟩
    exact (forward l ⟨m.ib,m.jb,y ▸ e⟩ one (five free) f).elim
  exact (k (earlier l m one free ad (fun e => eq (e.symm.trans y)) f g lt)).elim

end OnlineReachabilityPreservers.Amber
