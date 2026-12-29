import Spanning.GeneralCode
import Spanning.ScanRounding

namespace Spanning.GeneralRead
open Memory.CPU PairSet Multi Color Scan
variable {n : ℕ}

theorem max_entry (hn : 2 ≤ n) : 2*n ≤ n*n ∧ n*n ≤ cap n := by
  exact ⟨Nat.mul_le_mul_right n hn,
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (capacity n).1⟩

theorem query_fields (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (o : Axis I.graph (base m n) → Rows n) (z : Axis I.graph (base m n) → Choices n)
    {q : Code n} (eq : create I.graph hn m r o z = some q) :
    q.threshold ≤ n ∧ (∀ x, q.degrees x ≤ n) ∧ q.layers.length ≤ n+1 ∧
      ∀ t ∈ q.layers, Secure t.body.saved n ∧ Secure t.body.dict n ∧ t.twice ≤ cap n := by
  have a := (decode_general I hn m r o z).1 q eq
  have l : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    Nat.lt_two_pow_self.le
  have w := max_entry hn
  refine ⟨?_,?_,a.1.trans (Nat.add_le_add_right l 1),fun t h => ?_⟩
  · unfold create at eq
    dsimp only at eq
    split at eq
    · contradiction
    cases eq
    exact (delta_range I.graph hn m).2
  · unfold create at eq
    dsimp only at eq
    split at eq
    · contradiction
    cases eq
    intro v
    change (nb I.graph v).card ≤ n
    simpa using Finset.card_le_univ (nb I.graph v)
  · obtain ⟨b,c,d⟩ := a.2 _ h
    exact ⟨b,c,d.trans (w.1.trans w.2)⟩

end Spanning.GeneralRead
