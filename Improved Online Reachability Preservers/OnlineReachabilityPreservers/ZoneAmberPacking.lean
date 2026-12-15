import OnlineReachabilityPreservers.ZoneAmberOrder

/-! Choose a turn whose closing row is latest. The ordered row pair determines this rotation. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
def Peak (t : Corner rows) := Complete t ∧ t.i < t.k ∧ t.j < t.k

theorem pair {t r : Corner rows} (ht : Peak t) (hr : Peak r)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (i : t.i = r.i) (j : t.j = r.j) : t = r := by
  by_cases x : t.x = r.x
  · exact edge ht.1 hr.1 one x (common one i j)
  rcases listBefore_total (paths := rows) (i := t.i) t.xy.1 (i ▸ r.xy.1) x with a|b
  · exact (lt_asymm (across ht.1 hr.1 one free i j a)
      (show t.i < r.k by rw [i]; exact hr.2.1)).elim
  exact (lt_asymm (across hr.1 ht.1 one free i.symm j.symm (i ▸ b))
      (show r.i < t.k by rw [← i]; exact ht.2.1)).elim

theorem turn_marks (t : Corner rows) : Yew.marks (turn t) = Yew.marks t := by
  ext e
  simp only [Yew.marks,turn,mem_insert,mem_singleton]
  tauto

theorem peak {t : Corner rows} (h : Complete t) :
    ∃ r : Corner rows, Peak r ∧ Yew.marks r = Yew.marks t := by
  have ij := t.ij
  have jk := t.jk
  have ik := t.ik
  by_cases a : t.i < t.k ∧ t.j < t.k
  · exact ⟨t,⟨h,a⟩,rfl⟩
  by_cases b : t.j < t.i ∧ t.k < t.i
  · exact ⟨turn t,⟨h.rotate,b⟩,turn_marks _⟩
  have c : t.k < t.j ∧ t.i < t.j := by omega
  exact ⟨turn (turn t),⟨h.rotate.rotate,c⟩,(turn_marks _).trans (turn_marks _)⟩

def Sparse (rows : Fin p → List (Fin n)) (B : ℕ) :=
  ¬ ∃ f : Fin (B+1) → Corner rows, (∀ l, Peak (f l)) ∧ Packed f

theorem Sparse.cover {B : ℕ} (few : Sparse rows B) :
    ∃ E : Finset (Place n p), E.card ≤ 6*B ∧ ∀ t : Corner rows,
      Complete t → ¬ Disjoint (Yew.marks t) E := by
  by_contra miss
  obtain ⟨f,ok,pk⟩ := Detour.greedy_rows (r := B) 6 Yew.marks (@Peak n p rows)
    (fun t _ => six t) (fun E small => by
      by_contra none
      apply miss
      refine ⟨E,small,fun t h d => ?_⟩
      obtain ⟨r,hr,e⟩ := peak h
      exact none ⟨r,hr,e ▸ d⟩) (B+1) le_rfl
  exact few ⟨f,ok,pk⟩

end OnlineReachabilityPreservers.Amber
