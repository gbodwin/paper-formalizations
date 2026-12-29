import Spanning.Breadth
import Spanning.Certificate

namespace Spanning.State
open Breadth Finset
variable {n : ℕ} {G : Graph (Vertex n)} {s : State (Vertex n)}

theorem distinguish (x y z : Bool) (h : x ≠ y) :
    decide (x = z) ≠ decide (y = z) := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Each previously saved edge keeps its own separating cut.
The cut can be complemented separately on the two components
so that the new edge has equal endpoint colors. -/
theorem Built.saved_forest (h : Built G s) : IsForest s.saved := by
  induction h with
  | init => simp [IsForest,start]
  | @add t e old _ diff ih =>
    change IsForest (insert e t.saved)
    intro f mem
    rcases mem_insert.mp mem with rfl|prev
    · refine ⟨fun x => decide (t.label x = t.label f.2),by simp [diff],?_⟩
      intro g mg ne
      dsimp only
      rw [old.same g ((mem_insert.mp mg).resolve_left ne)]
    · obtain ⟨c,u,v⟩ := ih f prev
      let side (x : Vertex n) :=
        if t.label x = t.label e.2 then c e.2 else c e.1
      have fixed (g : Edge n) (mg : g ∈ t.saved) : side g.1 = side g.2 := by
        unfold side
        rw [old.same g mg]
      refine ⟨fun x => decide (c x = side x),?_,?_⟩
      · dsimp only
        rw [fixed f prev]
        exact distinguish _ _ _ u
      · intro g mg ne
        rcases mem_insert.mp mg with rfl|m
        · simp [side,diff]
        · dsimp only
          rw [v g m ne,fixed g m]

theorem Built.components (h : Built G s) (u v : Vertex n) :
    Reach s.saved u v ↔ s.label u = s.label v := by
  refine ⟨fun r => ?_,h.sound u v⟩
  have c := constant_on_walk (c := fun x => decide (s.label x = s.label v)) r
    (by intro e he; rw [h.same e he])
  simpa using c

theorem Built.root_count (h : Built G s) :
    s.saved.card + s.roots.card = n := by
  induction h with
  | init => simp [start,roots,Vertex]
  | @add t e old _ ne ih =>
    have del : (t.merge e).roots = t.roots.erase (t.label e.2) := by
      ext z
      constructor
      · intro m
        obtain ⟨x,_,rfl⟩ := mem_image.mp m
        simp only [merge]
        split
        · exact mem_erase.mpr ⟨ne,t.mem_roots _⟩
        · exact mem_erase.mpr ⟨by assumption,t.mem_roots _⟩
      · intro m
        obtain ⟨neq,inOld⟩ := mem_erase.mp m
        obtain ⟨x,hx,rfl⟩ := mem_image.mp inOld
        exact mem_image.mpr ⟨x,hx,by simp [merge,neq]⟩
    have fresh : e ∉ t.saved := fun a => ne (old.same e a)
    rw [del,card_erase_of_mem (t.mem_roots _)]
    have pos := card_pos.mpr (show t.roots.Nonempty from ⟨_,t.mem_roots e.1⟩)
    change (insert e t.saved).card + _ = _
    rw [card_insert_of_notMem fresh]
    omega

end Spanning.State
