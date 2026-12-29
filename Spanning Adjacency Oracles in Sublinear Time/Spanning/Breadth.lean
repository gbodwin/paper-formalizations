import Spanning.LevelBudget
import Spanning.Cuts

/-! Printed p. 1. The comparison algorithm uses a FIFO queue and
a bit per vertex. Each discovery appends at most one parent edge. -/
namespace Spanning.Breadth
open Finset
variable {n : ℕ} {I : Input n} {x y : Vertex n} {G : Graph (Vertex n)}

structure Data (n : ℕ) where
  seen : Finset (Vertex n)
  queue : List (Vertex n)
  edges : Graph (Vertex n)

def IsForest (G : Graph (Vertex n)) :=
  ∀ e ∈ G, ∃ c : Vertex n → Bool, c e.1 ≠ c e.2 ∧
    ∀ f ∈ G, f ≠ e → c f.1 = c f.2

theorem indispensable (h : IsForest G) {e : Edge n} (g : e ∈ G) :
    ¬Reach (G.erase e) e.1 e.2 := by
  obtain ⟨c,ne,ok⟩ := h e g
  exact fun r => ne (constant_on_walk r fun f hf =>
    ok f (mem_erase.mp hf).2 (mem_erase.mp hf).1)

theorem order_key (x y : Vertex n) : key x y = (x,y) ∨ key x y = (y,x) := by
  rcases le_total x y with h|h
  · exact .inl (by simp [key,min_eq_left h,max_eq_right h])
  · exact .inr (by simp [key,min_eq_right h,max_eq_left h])

theorem adjacent (g : key x y ∈ G) : Reach G x y := by
  rcases order_key x y with h|h <;> rw [h] at g
  · exact .edge g
  · exact (Reach.edge g).symm

theorem attach (h : IsForest G) (xy : x ≠ y)
    (free : ∀ f ∈ G, f.1 ≠ y ∧ f.2 ≠ y) : IsForest (insert (key x y) G) := by
  intro e he
  rcases mem_insert.mp he with rfl|g
  · refine ⟨fun v => decide (v = y),?_,?_⟩
    · rcases order_key x y with a|a <;> simp [a,xy]
    · intro f hf ne
      obtain ⟨a,b⟩ := free f ((mem_insert.mp hf).resolve_left ne)
      simp [a,b]
  · obtain ⟨c,ne,eq⟩ := h e g
    obtain ⟨a,b⟩ := free e g
    refine ⟨fun v => if v = y then c x else c v,by simpa [a,b] using ne,?_⟩
    intro f hf diff
    rcases mem_insert.mp hf with rfl|old
    · rcases order_key x y with o|o <;> simp [o]
    · obtain ⟨p,q⟩ := free f old
      simpa [p,q] using eq f old diff

structure Valid (I : Input n) (s : Data n) (T : Finset (Vertex n)) : Prop where
  done : T ⊆ s.seen
  waiting : ∀ v, v ∈ s.queue ↔ v ∈ s.seen ∧ v ∉ T
  unique : s.queue.Nodup
  connected : ∀ u ∈ s.queue, ∀ v ∈ s.queue, Reach s.edges u v
  scanned : ∀ u ∈ T, ∀ v ∈ I.neighbors u, v ∈ s.seen ∧ Reach s.edges u v
  sub : s.edges ⊆ I.graph
  ends : ∀ e ∈ s.edges, e.1 ∈ s.seen ∧ e.2 ∈ s.seen
  size : s.edges.card ≤ s.seen.card-1
  forest : IsForest s.edges

end Spanning.Breadth
