import Spanning.ComponentTrees
import Spanning.SavedForest

namespace Spanning.Breadth
open Finset
variable {n : ℕ} {G H : Graph (Vertex n)} {s : State (Vertex n)}

open Classical in
noncomputable def parts (G : Graph (Vertex n)) := univ.image (Reach G)

theorem parts_eq (h : Spans G H) : parts G = parts H := by
  have e : Reach G = Reach H := funext fun a => funext fun b => propext (h.2 a b)
  rw [parts,parts,e]

theorem parts_roots (h : State.Built G s) : (parts s.saved).card = s.roots.card := by
  classical
  let f := fun (l v : Vertex n) => l = s.label v
  have e : Reach s.saved = f ∘ s.label :=
    funext fun a => funext fun b => propext (h.components a b)
  have inject : Set.InjOn f (↑s.roots : Set (Vertex n)) := by
    intro a ha b _ eq
    obtain ⟨x,_,u⟩ := mem_image.mp ha
    have p : f a x := u.symm
    rw [eq] at p
    exact u.symm.trans (Eq.symm p)
  rw [parts,e,← image_image]
  exact card_image_of_injOn inject

theorem smallest_spanning (h : Spans G H) :
    n ≤ H.card+(parts G).card := by
  obtain ⟨t,b,a⟩ := forest_exists H
  rw [parts_eq h,parts_eq a,parts_roots b]
  exact b.root_count.symm.le.trans (Nat.add_le_add_right (card_le_card a.1) _)

theorem forest_size (h : Spans G H) (a : IsForest H) :
    H.card+(parts G).card = n := by
  obtain ⟨t,b,p⟩ := forest_exists H
  have r : Spans H H := ⟨Subset.rfl,fun _ _ => Iff.rfl⟩
  have e := ((minimal_iff r).mpr a).2 _ p.1 p
  rw [parts_eq h,← e,parts_roots b]
  exact b.root_count

theorem bfs_optimal (I : Input n) :
    (run I).edges.card+(parts I.graph).card = n ∧
      ∀ J, Spans I.graph J → (run I).edges.card ≤ J.card := by
  obtain ⟨a,b,_⟩ := breadth_first I
  have eq := forest_size a b
  refine ⟨eq,fun J j => ?_⟩
  have low := smallest_spanning j
  omega

end Spanning.Breadth
