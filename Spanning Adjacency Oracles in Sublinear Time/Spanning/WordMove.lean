import Spanning.WordEdit
import Spanning.WordDraw

namespace Spanning.Memory.Bounds
open Sampling Random CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

/-- All partial shifts of a key and all intermediate allocations when
descending and returning in the insertion stack. -/
theorem trie_range (h : Limits n L R) (z : Safe a H b L (f+1)) (e : Edge n)
    (k x : ℕ) (le : k ≤ height n) (sm : x ≤ Spanning.address e) :
    Fits L k ∧ Fits L x ∧ Fits L (H.top+(k+1)) := by
  have s := space h
  have y : height n = L+L := by rw [h.lg]; rfl
  have q := z.nodes
  rw [Nat.succ_mul] at q
  have w := smaller s.nodes (show H.top+(k+1) ≤ _ by omega)
  have c := sm.trans (Spanning.fits e).le
  rw [y] at c
  exact ⟨smaller w (by omega),smaller s.shift c,w⟩

theorem copy_range (s : Space n L) (h : Safe a H b L (f+1)) {e : Edge n}
    (yes : b < L) (t : Retained a b (some e)) (dest : Vertex n) (k : ℕ) :
    let i := a.names (if isHere a b e.1 then e.1 else e.2)
    k ≤ a.table.count i →
      Fits L k ∧ Fits L (a.table.mem.last+k) ∧ Fits L (a.table.count dest+k) ∧
      ∀ p, Fits L (copyLoop a.table.mem a.names dest (a.table.head dest) k p).val.root := by
  intro i less
  have ok := h.links
  rw [Nat.succ_mul] at ok
  have size : a.table.count i < 2^L :=
    (source_small t).trans_le (Nat.pow_le_pow_right (by decide) yes)
  have d := h.live.count dest
  have w := smaller s.links (show a.table.mem.last+k ≤ _ by omega)
  refine ⟨smaller w (Nat.le_add_left ..),w,smaller w (Nat.add_le_add_right d _),?_⟩
  intro p
  rw [(copy_spec _ _ _ _ _ _).1]
  obtain ⟨_,l,v⟩ := slide_cells a.table.mem a.names dest (a.table.head dest) k p
    h.live.links (h.live.heads dest)
  exact smaller w (l.trans v.le)

theorem len_steps (h : Limits n L R) (le : b ≤ L) :
    Fits L (2^(b+1)+1) ∧ Fits L ((2^(b+1)+1)*R) := by
  have z := (batches_cap h le).2.2.2
  unfold State.lengthAt at z
  have lp := h.basic.1
  have y := smaller z (Nat.le_mul_of_pos_right _ (show 0 < L*99 by omega))
  exact ⟨smaller y (Nat.le_mul_of_pos_right _ h.rp),y⟩

end Spanning.Memory.Bounds
