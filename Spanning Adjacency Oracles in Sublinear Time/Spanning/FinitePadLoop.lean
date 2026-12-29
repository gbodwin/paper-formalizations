import Spanning.FinitePadding

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}
  {B : Banks n L} {v : Vertex n} {r : Index (Vertex n)}

theorem fill_padded (h : Limits n L R) (I : Input n) (b : ℕ) (xs : List (Vertex n))
    (le : xs.length ≤ n) : Padded L v (fill a v I.degree b xs) := by
  induction xs with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at le
    rw [fill]
    split
    · exact edit_padded h I x true (ih (by omega))
        (fill_rows a v h.nLarge I.degree_small b xs (by omega)) (fun _ => le)
    · exact ih (by omega)

theorem drop_padded (h : Limits n L R) (I : Input n) (m : Memory.Table (Vertex n))
    (active : Bool) (i : Vertex n) (p : Padded L v r) (t : Rows r n) :
    Padded L v (dropOne m I.degree active i r) := by
  rw [dropOne]
  split
  · generalize m.count i = k
    generalize m.head i = j
    induction k generalizing j r with
    | zero => exact p
    | succ k ih =>
      rw [remove]
      exact ih (edit_padded h I _ false p t (by simp)) (delete_ok t I.degree _) _
  · exact p

theorem reindex_exact (h : Limits n L R) (z : Tags L a) (I : Input n) (o : Order n) (le : b ≤ L) :
    decodeBanks o.base (reindex L a I.degree o b) = (resetSlots L a I.degree o b).val.index := by
  apply decode_ok (reindex_ok h z I o le)
  have s : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  rw [resetSlots_eq h z I o le,(rebuild_spec _ _ _ _ s h.nLarge).1]
  apply fill_padded h I
  rw [← List.toFinset_card_of_nodup o.unique,o.all,Finset.card_univ,Fintype.card_fin]

theorem erase_exact (h : Limits n L R) (z : Safe a H b L f) (I : Input n)
    (active : Bool) (i : Vertex n) (t : Rows r n) (m : Represents r B) (p : Padded L v r) :
    decodeBanks v (eraseCluster a.table I.degree active i B) =
      (removeGroup L a.table I.degree active i r).val := by
  apply decode_ok (erase_cluster h I active i t m)
  have s : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  rw [remove_group h z I active i t,(subtract_spec _ _ s _ _ _).1]
  exact drop_padded h I _ active i p t

end Spanning.Memory.Register
