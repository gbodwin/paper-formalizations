import Spanning.FiniteBankEdit

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b : ℕ} {a : Live (Vertex n)}

def fillBanks (a : Live (Vertex n)) (base : Vertex n)
    (d : Vertex n → ℕ) (lo up : W L) : List (Vertex n) → Banks n L
| [] => blankBanks L base
| x::xs =>
  let r := fillBanks a base d lo up xs
  if (inside a lo up x).val then editBanks true r d x else r

theorem fill_banks (h : Limits n L R) (z : Tags L a) (base : Vertex n)
    (I : Input n) (lo up : W L) (left : lo.val = 2^b) (right : up.val = 2^(b+1))
    (xs : List (Vertex n)) (le : xs.length ≤ n) :
    Represents (fillLoop L a base I.degree (2^b) (2^(b+1)) xs).val
      (fillBanks a base I.degree lo up xs) := by
  induction xs with
  | nil => exact blank_ok L base
  | cons x xs ih =>
    rw [List.length_cons] at le
    have s : ∀ y, I.degree y < 2^L := fun y => (I.degree_small y).trans_le h.basic.2.2.1
    have r : Rows (fillLoop L a base I.degree (2^b) (2^(b+1)) xs).val xs.length := by
      rw [(fill_spec _ _ _ s b xs).1]
      exact fill_rows a base h.nLarge (I.degree_small) b xs (by omega)
    have m := ih (by omega)
    simp only [fillLoop,seq_val,fillBanks,inside_eq z,left,right,test]
    split
    · exact bank_push h I x r le m
    · exact m

def reindex (L : ℕ) (a : Live (Vertex n)) (d : Vertex n → ℕ) (o : Order n) (b : ℕ) :=
  let lo := power L b
  fillBanks a o.base d lo (plus lo lo) o.listed

theorem reindex_ok (h : Limits n L R) (z : Tags L a) (I : Input n) (o : Order n) (le : b ≤ L) :
    Represents (resetSlots L a I.degree o b).val.index (reindex L a I.degree o b) := by
  obtain ⟨left,right⟩ := power_eq h le
  have len : o.listed.length ≤ n := by
    rw [← List.toFinset_card_of_nodup o.unique,o.all,Finset.card_univ,Fintype.card_fin]
  simp only [resetSlots,reindex,insert_slots h z o.base I _ _ left right o.listed len]
  exact fill_banks h z o.base I _ _ left right _ len

end Spanning.Memory.Register
