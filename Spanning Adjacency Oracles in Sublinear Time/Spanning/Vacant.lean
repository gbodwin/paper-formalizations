import Spanning.Engine
import Spanning.Scan

/-! Resolve the empty-pool branch by a header scan. Neither the graph
edge set nor the filtered pool needs to be formed for this test. -/
namespace Spanning.Sampling.Machine
open State Finset
variable {n b L : ℕ} {I : Input n} {s : State (Vertex n)} {m : Machine n}

def massAt (m : Machine n) (L : ℕ) := (scan (weightsAt m.store.index) 0 L).mass

theorem Valid.headers (v : Valid m I s b) (large : n ≤ 2^L) :
    m.massAt L = total (pool I.graph s b) (copies s b) := by
  have small : ∀ x ∈ vertices s b, I.degree x < 2^L := fun x _ =>
    (I.degree_small x).trans_le large
  have eq : I.degree = valence I.graph := funext fun x => (I.valence_eq x).symm
  simp only [massAt,scan_eq,v.data.group.cumulative_eq small,eq]
  exact total_eq _ (fun _ h => (I.simple _ h).ne) _ _

theorem Valid.nonempty (v : Valid m I s b) (large : n ≤ 2^L) :
    0 < m.massAt L ↔ (pool I.graph s b).Nonempty := by
  rw [v.headers large]
  constructor
  · intro pos
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty] at pos
    simp [total] at pos
  · intro live
    have h : (pool I.graph s b).card ≤ total (pool I.graph s b) (copies s b) := by
      simpa [total] using sum_le_sum (s := pool I.graph s b) (fun e he => (copies_valid he).1)
    exact (card_pos.mpr live).trans_le h

theorem Valid.reads (v : Valid m I s b) (large : n ≤ 2^L)
    {x : ℕ} (ticket : x < m.massAt L) :
    let w := weightsAt m.store.index
    let r := scan w x L
    r.reads = L ∧ r.mass = m.massAt L ∧
      ∃ i < L, r.bucket = some i ∧ Band (groups (vertices s b) I.degree i) I.degree (2^(i+1)) ∧
        0 < (m.store.index i).count := by
  have small : ∀ y ∈ vertices s b, I.degree y < 2^L := fun y _ =>
    (I.degree_small y).trans_le large
  have h : m.massAt L = total (vertices s b) I.degree := by
    simp only [massAt,scan_eq,v.data.group.cumulative_eq small]
  rw [h] at ticket ⊢
  exact scan_valid v.data.group small ticket

end Spanning.Sampling.Machine
