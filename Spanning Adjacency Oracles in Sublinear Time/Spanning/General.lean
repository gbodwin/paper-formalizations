import Spanning.Scales

/-! Printed pp. 16–18 and 21–22. General-graph stretch for the OR of
bucket queries. The predicates are evaluated only on input edges.
Vertices that are unassigned receive a dummy self label for the proof of the
spoke invariant. Their assigned bit remains false in the actual tests. -/
namespace Spanning
open Finset

namespace Mode
def stretch : Mode → ℕ
| three => 3
| five => 5
end Mode

variable {V : Type} [DecidableEq V] {G : Graph V}

structure Table (G : Graph V) (m : Mode) where
  c : V → V
  assigned : V → Bool
  covered : Covered G c
  data : Records V
  ok : Coherent G m c data

namespace Table

variable {m : Mode} (t : Table G m)

def test (e : V × V) : Bool :=
  decide (t.c e.1 ≠ t.c e.2) &&
    !(decide (m.key t.c e.1 e.2 ∈ t.data.dict) || decide (m.key t.c e.2 e.1 ∈ t.data.dict))

theorem path {e : V × V} (no : t.test e = false) :
    Short t.data.edges e.1 e.2 m.stretch := by
  let s := t.ok.stars t.covered
  by_cases eq : t.c e.1 = t.c e.2
  · have h : 2 ≤ m.stretch := by cases m <;> decide
    exact (s.same (x := e.1) (y := e.2) eq).relax h
  have a : m.key t.c e.1 e.2 ∈ t.data.dict ∨ m.key t.c e.2 e.1 ∈ t.data.dict := by
    by_cases a : m.key t.c e.1 e.2 ∈ t.data.dict
    · exact .inl a
    · exact .inr (by simpa [test,eq,a] using no)
  suffices ∀ u v, m.key t.c u v ∈ t.data.dict → Short t.data.edges u v m.stretch by
    rcases a with h|h
    · exact this _ _ h
    · exact (this _ _ h).symm
  intro u v hv
  obtain ⟨x,y,h,l⟩ := t.ok.sound _ hv
  cases m with
  | three =>
    change (x,t.c y) = (u,t.c v) at h
    obtain ⟨rfl,hy⟩ := Prod.mk.inj h
    exact s.via_path (x := x) (y := v) ⟨y,hy,l⟩
  | five =>
    change (t.c x,t.c y) = (t.c u,t.c v) at h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    exact s.between_path (x := u) (y := v) ⟨x,y,hx,hy,l⟩

def accepts (degree : V → ℕ) (ell : ℕ) (e : V × V) : Bool :=
  decide (e ∈ t.data.edges) ||
    (t.assigned e.1 && t.assigned e.2 &&
      decide (min (degree e.1) (degree e.2) ≤ 2*ell) && t.test e)

variable {I : Type} [Fintype I]

def unionGraph (T : I → Table G m) (degree : V → ℕ) (ell : I → ℕ) (low : ℕ) :=
  G.filter fun e => min (degree e.1) (degree e.2) < low ∨
    ∃ i, (T i).accepts degree (ell i) e = true

theorem stretch (T : I → Table G m) (degree : V → ℕ) (ell : I → ℕ) (low : ℕ)
    (cover : ∀ e ∈ G, let d := min (degree e.1) (degree e.2); low ≤ d → ∃ i, ell i ≤ d ∧ d < 2*ell i)
    (ready : ∀ i v, ell i ≤ degree v → (T i).assigned v = true) :
    Spanner G (unionGraph T degree ell low) m.stretch := by
  let H := unionGraph T degree ell low
  have incl : ∀ i, (T i).data.edges ⊆ H := by
    intro i e he
    exact mem_filter.mpr ⟨(T i).ok.sub he,.inr ⟨i,by simp [accepts,he]⟩⟩
  apply spanner_of_edges (filter_subset _ _)
  intro e he
  have one : 1 ≤ m.stretch := by cases m <;> decide
  by_cases yes : e ∈ H
  · exact (Short.edge (G := H) (x := e.1) (y := e.2) yes).relax one
  have high : low ≤ min (degree e.1) (degree e.2) :=
    le_of_not_gt fun lo => yes (mem_filter.mpr ⟨he,.inl lo⟩)
  obtain ⟨i,lo,hi⟩ := cover e he high
  have a := ready i e.1 (le_trans lo (min_le_left _ _))
  have b := ready i e.2 (le_trans lo (min_le_right _ _))
  have no : (T i).test e = false := by
    cases eq : (T i).test e with
    | false => rfl
    | true =>
      exact False.elim (yes (mem_filter.mpr ⟨he,.inr ⟨i,by simp [accepts,a,b,hi.le,eq]⟩⟩))
  exact ((T i).path no).mono (incl i)

end Table
end Spanning
