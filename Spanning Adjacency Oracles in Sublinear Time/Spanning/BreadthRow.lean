import Spanning.BreadthPush

namespace Spanning.Breadth
open Finset
variable {n : ℕ} {I : Input n} {x y : Vertex n} {s : Data n} {T : Finset (Vertex n)}

def step (s : Data n) (x y : Vertex n) := if y ∈ s.seen then s else push s x y

theorem Valid.one (a : Valid I s T) (p : x ∈ s.queue) (g : y ∈ I.neighbors x) :
    let t := step s x y
    Valid I t T ∧ x ∈ t.queue ∧ s.edges ⊆ t.edges ∧ s.seen ⊆ t.seen ∧ y ∈ t.seen ∧
      Reach t.edges x y := by
  by_cases h : y ∈ s.seen
  · simp only [step,ite_eq_left h]
    refine ⟨a,p,Subset.rfl,Subset.rfl,h,?_⟩
    by_cases d : y ∈ T
    · have b : x ∈ I.neighbors y := by
        rw [I.exactList,key_swap]
        exact (I.exactList _ _).mp g
      exact (a.scanned y d x b).2.symm
    exact a.connected _ p _ ((a.waiting y).mpr ⟨h,d⟩)
  · simp only [step,ite_eq_right h]
    refine ⟨a.push_ok p h g,List.mem_append_left _ p,subset_insert _ _,subset_insert _ _,
      mem_insert_self _ _,adjacent (mem_insert_self _ _)⟩

def scan (x : Vertex n) (s : Data n) (xs : List (Vertex n)) :=
  xs.foldl (fun z v => step z x v) s

theorem Valid.row (a : Valid I s T) (p : x ∈ s.queue)
    (xs : List (Vertex n)) (ok : ∀ v ∈ xs, v ∈ I.neighbors x) :
    let t := scan x s xs
    Valid I t T ∧ x ∈ t.queue ∧ s.edges ⊆ t.edges ∧ s.seen ⊆ t.seen ∧
      ∀ v ∈ xs, v ∈ t.seen ∧ Reach t.edges x v := by
  induction xs generalizing s with
  | nil => exact ⟨a,p,Subset.rfl,Subset.rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨b,q,l,r,z,t⟩ := a.one p (ok y (by simp))
    obtain ⟨c,u,d,e,f⟩ := ih b q (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    refine ⟨c,u,Subset.trans l d,Subset.trans r e,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · exact ⟨e z,t.mono d⟩
    · exact f v m

end Spanning.Breadth
