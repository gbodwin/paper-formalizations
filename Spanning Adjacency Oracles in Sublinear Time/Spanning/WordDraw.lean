import Spanning.WordSpace

namespace Spanning.Memory.Bounds
open Sampling Random CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

theorem position {i x : ℕ} (s : Space n L) (row : i < L) (col : x < n) :
    Fits L (CPU.address n i x).val :=
  smaller s.entries (address_safe n i x L row col).le

theorem choice_lt {m i j w : ℕ} {z : Rect j w} (ok : (decode m z).val = some i) :
    i < m := by
  rw [(decode_spec m z).1] at ok
  exact chosen_lt ok

theorem header_index {x j w : ℕ} {z : Rect j w}
    (p : (decode (header a.index 0 L).val.mass z).val = some x) :
    (header a.index x L).val.bucket.getD 0 < L := by
  have q := choice_lt p
  rw [(header_spec _ _ _).1,scan_eq] at q
  obtain ⟨i,t,u,_⟩ := scan_live (x := x) (w := weightsAt a.index) (L := L) q
  rw [(header_spec _ _ _).1,u]
  exact t

theorem chosen_slot {j w i x : ℕ} {z : Rect j w} (s : Space n L)
    (h : Safe a H b L f) (row : i < L) (q : (decode (a.index i).count z).val = some x) :
    x < n ∧ Fits L (CPU.address n i x).val ∧ Fits L (2^(i+1)) := by
  have col := (choice_lt q).trans_le (h.live.rows.counts i)
  exact ⟨col,position s row col,smaller s.shift
    (Nat.pow_le_pow_right (by decide) (row.trans_le (Nat.le_add_right L L)))⟩

theorem word_values (s : Space n L) {k : ℕ} (le : k ≤ L+L) (a : Block k) :
    Fits L (2^k) ∧ Fits L (word k a).val := by
  have z := smaller s.shift (Nat.pow_le_pow_right (by decide) le)
  rw [(word_spec k a).1]
  exact ⟨z,smaller z (Random.fits k a).le⟩

theorem flat_bit (h : Limits n L R) (p : Fin (Port.depth n L R)) (q : Fin (128*L))
    (x : Fin (L+L)) :
    let off := (p.val*(128*L)+q.val)*(L+L)+x.val
    off < bits n L R ∧ Fits L off := by
  intro off
  have e : bits n L R = Port.depth n L R * (128*L) * (L+L) := by
    unfold bits Port.depth
    ring
  have a := address_safe _ _ _ _ p.isLt q.isLt
  have b : off < bits n L R := by
    rw [e]
    exact address_safe _ _ _ _ a x.isLt
  exact ⟨b,smaller (tape_cap h).2.2 b.le⟩

end Spanning.Memory.Bounds
