import Spanning.BreadthVisit

/-! Unit events are a root attempt, removing a queue head and opening its row,
or processing one adjacency entry. Each uses a bounded number of indexed
accesses, FIFO operations and output appends. -/
namespace Spanning.Breadth
open Finset
variable {n : ℕ} {I : Input n} {x y : Vertex n} {s : Data n} {T : Finset (Vertex n)}

structure Result (n : ℕ) where
  edges : Graph (Vertex n)
  events : ℕ

def Result.add (r : Result n) (d : ℕ) : Result n := ⟨r.edges,r.events+d⟩

def loop (I : Input n) : ℕ → Data n → List (Vertex n) → Result n
  | 0, a, _ => ⟨a.edges,0⟩
  | f+1, a, roots =>
    match a.queue with
    | x::_ => (loop I f (visit I a x) roots).add (I.degree x + 1)
    | [] =>
      match roots with
      | [] => ⟨a.edges,0⟩
      | y::ys => (loop I f (restart a y) ys).add 1

def Complete (I : Input n) (T : Finset (Vertex n)) (rs : List (Vertex n)) (g : Result n) :=
  Spans I.graph g.edges ∧ IsForest g.edges ∧ g.edges.card ≤ n-1 ∧
    g.events + T.card + (∑ v ∈ T, I.degree v) = rs.length + n + 2*I.graph.card

def Cover (s : Data n) (rs : List (Vertex n)) := ∀ v, v ∈ s.seen ∨ v ∈ rs

theorem Valid.finish (h : Valid I s T) (all : T = univ) :
    Complete I T [] ⟨s.edges,0⟩ := by
  subst T
  refine ⟨spans_of_edges h.sub ?_,h.forest,h.size.trans ?_,?_⟩
  · intro e he
    exact (h.scanned e.1 (mem_univ _) e.2
      ((I.exactList _ _).mpr (by rw [canonical I.simple he]; exact he))).2
  · apply Nat.sub_le_sub_right
    simpa [Vertex] using card_le_univ s.seen
  · simp [Levels.handshake,Vertex]

theorem Valid.exhausted (h : Valid I s T) (c : Cover s []) (e : s.queue = []) :
    T = univ := by
  apply eq_univ_of_forall
  intro v
  by_contra bad
  have b : v ∈ s.seen := by simpa using c v
  have m := (h.waiting v).mpr ⟨b,bad⟩
  simp [e] at m

theorem loop_ok (f : ℕ) (rs : List (Vertex n)) (h : Valid I s T)
    (c : Cover s rs) (fuel : n+rs.length ≤ T.card+f) :
    Complete I T rs (loop I f s rs) := by
  induction f generalizing T s rs with
  | zero =>
    have b : T.card ≤ n := by simpa [Vertex] using card_le_univ T
    have e : rs = [] := List.length_eq_zero_iff.mp (by omega)
    have all : T = univ := eq_of_subset_of_card_le (subset_univ _)
      (by simp [Vertex]; omega)
    subst rs
    exact h.finish all
  | succ f ih =>
    cases eq : s.queue with
    | cons x xs =>
      rw [loop.eq_def]
      simp only [eq]
      obtain ⟨u,v,ne⟩ := h.visit_ok eq
      have g := ih rs u (fun y => (c y).imp_left (fun m => v m))
        (by rw [card_insert_of_notMem ne]; omega)
      refine ⟨g.1,g.2.1,g.2.2.1,?_⟩
      have a := g.2.2.2
      rw [card_insert_of_notMem ne,sum_insert ne] at a
      simp only [Result.add]
      omega
    | nil =>
      rw [loop.eq_def]
      simp only [eq]
      cases rs with
      | nil => exact h.finish (h.exhausted c eq)
      | cons y ys =>
        obtain ⟨u,v,w⟩ := h.restart_ok eq y
        have k : Cover (restart s y) ys := by
          intro z
          rcases c z with old|r
          · exact .inl (v old)
          rcases List.mem_cons.mp r with rfl|r
          · exact .inl w
          · exact .inr r
        have g := ih ys u k (by simp only [List.length_cons] at fuel; omega)
        refine ⟨g.1,g.2.1,g.2.2.1,?_⟩
        have a := g.2.2.2
        simp only [Result.add,List.length_cons]
        omega

end Spanning.Breadth
