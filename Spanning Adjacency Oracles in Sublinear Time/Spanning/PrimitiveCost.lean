import Spanning.Primitive
import Spanning.Neighbor

namespace Spanning.Random
open Sampling Sampling.Machine Finset
variable {n b L i : ℕ} {I : Input n} {M : Machine n} {s : State (Vertex n)}
  {A : Type} {d w : ℕ}

theorem pick_budget {m : ℕ} (hi : m ≤ 2^w) {f : ℕ → Code A}
    (h : ∀ x < m, Program.budget w (f x) d) :
    Program.budget w (pick m f) (d+1) := by
  unfold pick
  split
  · exact ⟨hi,h⟩
  · trivial

theorem small_power (n L : ℕ) (large : n ≤ 2^L) : n ≤ 2^(L+L) :=
  large.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem header_bound (v : Machine.Valid M I s b) (large : n ≤ 2^L) :
    M.massAt L ≤ 2^(L+L) := by
  have small : ∀ x ∈ vertices s b, I.degree x < 2^L :=
    fun x _ => (I.degree_small x).trans_le large
  rw [massAt,scan_eq]
  change cumulative (weightsAt M.store.index) L ≤ _
  rw [v.data.group.cumulative_eq small,pow_add]
  have size : (vertices s b).card ≤ 2^L := (card_le_univ _).trans
    (by rw [Fintype.card_fin];exact large)
  calc
    _ ≤ ∑ _ ∈ vertices s b, 2^L := sum_le_sum fun x h => (small x h).le
    _ = (vertices s b).card * 2^L := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

theorem fresh_budget (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    {f : ℕ → Code A} (h : ∀ i ∈ indices (vertices s b) I.degree, Program.budget (L+L) (f i) d) :
    Program.budget (L+L) (newBin M L f) (d+1) :=
  pick_budget (header_bound v large) fun _ hz => h _ (bin_inside v large hz).1

theorem correction_budget (v : Machine.Valid M I s b) (lp : 0 < L)
    {e : Edge n} (he : e ∈ State.pool I.graph s b)
    {yes restart : Code A} (y : Program.budget (L+L) yes d)
    (z : Program.budget (L+L) restart d) :
    Program.budget (L+L) (orient M b e yes restart) (d+1) := by
  have cap : countEnds M b e ≤ 2^(L+L) := by
    rw [ends_eq v]
    exact (copies_valid he).2.trans ((Nat.pow_one 2).symm.le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  apply pick_budget cap
  intro x _
  split
  · exact y
  · exact z

end Spanning.Random
