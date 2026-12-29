import Spanning.Pays

namespace Spanning.Memory
open Meter
variable {n : ℕ} {A : Type} {C r t : ℕ} {u v : Meter n A}

theorem Pays.relax (h : Pays C u v r) (le : r ≤ t) : Pays C u v t := by
  cases h with
  | finish => exact .finish _ _
  | toss pos ok g => exact .toss pos (by omega) g
  | item x pos ok g => exact .item x pos (by omega) g
  | fund k ok g => exact .fund k (by omega) g
  | spend k ok g => exact .spend k (by omega) g

theorem Pays.coin_pair (m : ℕ) {f g : ℕ → Meter n A}
    (b : t+1 ≤ r+C) (h : ∀ i, Pays C (f i) (g i) t) :
    Pays C (Meter.toss m f) (Meter.toss m g) r := by
  unfold Meter.toss
  split
  · exact .toss (by assumption) b h
  · exact .finish _ _

theorem Pays.list_pair (x : Vertex n) (m : ℕ) {f g : Edge n → Meter n A}
    (b : t+1 ≤ r+C) (h : ∀ i, Pays C (f i) (g i) t) :
    Pays C (Meter.item x m f) (Meter.item x m g) r := by
  unfold Meter.item
  split
  · exact .item _ (by assumption) b h
  · exact .finish _ _

end Spanning.Memory
