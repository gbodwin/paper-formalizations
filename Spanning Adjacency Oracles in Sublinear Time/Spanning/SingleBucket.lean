import Spanning.SingleStep

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n}
  {H : RAM.Heap} {s : State (Vertex n)}

/-- Only legal changes are counted here. Samples which fail to yield
a merge perform no update and belong to the separate sampling bill. -/
def Moves (I : Input n) (b : ℕ) : State (Vertex n) → List (Edge n) → Prop
| _, [] => True
| s, e::es => e ∈ State.successes I.graph s b ∧ Moves I b (s.merge e) es

def changes (I : Input n) (o : Order n) (b : ℕ) :
    Cells n L → RAM.Heap → List (Edge n) → ℕ
| _, _, [] => 0
| C, H, e::es =>
  let t := changeCells C I.degree o b H (some e)
  t.steps+8 + changes I o b t.val.1 t.val.2 es

theorem all_changes (h : Limits n L R) (o : Order n) (C : Cells n L)
    (z : Safe (Register.view o.base C) H b L f) (stage : b < L)
    (m : Models (Register.view o.base C) M.store) (v : Machine.Valid M I s b)
    (es : List (Edge n)) (ok : Moves I b s es) (fits : es.length ≤ f) :
    changes I o b C H es ≤ (s.low b).card * scale n L := by
  induction es generalizing f C H M s with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    cases f with
    | zero => simp at fits
    | succ f =>
      rw [List.length_cons,Nat.succ_le_succ_iff] at fits
      rw [Moves] at ok
      obtain ⟨z',m',v',c⟩ := per_step h o C z stage m v ok.1
      have q := ih _ z' m' v' ok.2 fits
      rw [changes]
      apply (Nat.add_le_add c q).trans
      rw [← Nat.add_mul,Nat.add_comm]
      exact Nat.mul_le_mul_right _ (State.low_drop ok.1)

theorem bucket_time (h : Limits n L R) (o : Order n) (a : Live (Vertex n))
    (tag : Tags L a) (z : Safe (Register.view o.base (refillCells L a I.degree o b)) H b L f)
    (stage : b < L)
    (m : Models (Register.view o.base (refillCells L a I.degree o b)) M.store)
    (v : Machine.Valid M I s b) (es : List (Edge n)) (ok : Moves I b s es)
    (fits : es.length ≤ f) :
    resetCost L a I.degree o b + changes I o b (refillCells L a I.degree o b) H es ≤
      2*n*(12*L+19)+2+n*((L+L+13)*(12*L+32)) := by
  have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  rw [reset_cost,resetSlots_eq h tag I o stage.le]
  apply Nat.add_le_add (rebuild_spec a I.degree o b d h.nLarge).2
  have ht : height n = L+L := by rw [h.lg];rfl
  have size : (s.low b).card ≤ n := by
    simpa [Vertex] using card_le_univ (s.low b)
  apply (all_changes h o _ z stage m v es ok fits).trans
  rw [scale,ht]
  exact Nat.mul_le_mul_right _ size

end Spanning.Memory.Single
