import Spanning.FiniteBankFill

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap} {B : Banks n L}

def eraseBanks (c : Chain (Vertex n)) (d : Vertex n → ℕ) :
    ℕ → W L → Banks n L → Banks n L
| 0, _, r => r
| k+1, p, r => eraseBanks c d k (enc L (c.tail p.val)) (editBanks false r d (c.vertex p.val))

theorem erase_banks (h : Limits n L R) (I : Input n) (c : Chain (Vertex n))
    (k : ℕ) (p : W L) {r : Index (Vertex n)} (ok : Rows r n)
    (m : Represents r B) :
    Represents (removeSlots L c I.degree k p r).val (eraseBanks c I.degree k p B) := by
  induction k generalizing p r B with
  | zero => exact m
  | succ k ih =>
    have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
    have r' : Rows (changeRow L false r I.degree (c.vertex p.val)).val n := by
      rw [(change_spec false r I.degree _ (d _)).1]
      exact delete_ok ok I.degree _
    simp only [removeSlots,eraseBanks,adjust_pop h ok I]
    exact ih _ r' (bank_pop h I _ ok m)

def eraseCluster (m : Memory.Table (Vertex n)) (d : Vertex n → ℕ)
    (useRow : Bool) (i : Vertex n) (r : Banks n L) : Banks n L :=
  if useRow then eraseBanks m.mem d (enc L (m.count i)).val (enc L (m.head i)) r else r

theorem erase_cluster (h : Limits n L R) (I : Input n)
    (active : Bool) (i : Vertex n) {r : Index (Vertex n)} (ok : Rows r n) (m : Represents r B) :
    Represents (removeGroup L a.table I.degree active i r).val (eraseCluster a.table I.degree active i B) := by
  cases active with
  | false => exact m
  | true =>
    simp only [removeGroup,eraseCluster,ite_true]
    exact erase_banks h I _ _ _ ok m

end Spanning.Memory.Register
