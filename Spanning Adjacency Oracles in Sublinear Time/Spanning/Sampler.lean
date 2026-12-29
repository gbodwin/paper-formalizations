import Spanning.Counts
import Spanning.Interface

/-! Entire two-level sampler on arbitrary-order adjacency lists. The
probability of a directed incidence is computed from ticket counts, slot
counts, threshold counts and list positions. -/
namespace Spanning.Sampling
open Finset
variable {n : ℕ} {I : Input n} {s : State (Vertex n)} {b L : ℕ}
  {a : Index (Vertex n)}

def positions (I : Input n) (x : Vertex n) (e : Vertex n × Vertex n) :=
  univ.filter fun j : Fin (I.degree x) => key x ((I.neighbors x).get j) = e

theorem positions_card {x : Vertex n} {e : Vertex n × Vertex n} (g : e ∈ I.graph)
    (endp : x = e.1 ∨ x = e.2) : (positions I x e).card = 1 := by
  obtain ⟨j,hj⟩ := I.entry_onto x e g endp
  have eq : positions I x e = {j} := by
    ext i
    simp only [positions,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hi => I.entry_inj x _ _ (hi.trans hj.symm),fun eq => eq.symm ▸ hj⟩
  rw [eq,card_singleton]

def via (I : Input n) (s : State (Vertex n)) (b L : ℕ) (a : Index (Vertex n))
    (e : Vertex n × Vertex n) (x : Vertex n) : ℚ :=
  let i := Nat.log 2 (I.degree x)
  if x = e.1 ∨ x = e.2 then
    groupProb a L i *
      (oneSlot (a i) (2^(i+1)) I.degree x / accepted a (vertices s b) I.degree i) *
      ((positions I x e).card / (I.degree x : ℚ))
  else 0

theorem via_eq (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    {x : Vertex n} (hx : x ∈ vertices s b) {e : Vertex n × Vertex n} (g : e ∈ I.graph) :
    via I s b L a e x =
      if x = e.1 ∨ x = e.2 then 1 / (total (vertices s b) I.degree : ℚ) else 0 := by
  unfold via
  dsimp only
  split
  · rename_i endp
    have pos : 0 < I.degree x := by
      rw [← I.valence_eq]
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨g,endp⟩⟩
    have mem : x ∈ groups (vertices s b) I.degree (Nat.log 2 (I.degree x)) :=
      mem_group.mpr ⟨hx,pos.ne',rfl⟩
    rw [positions_card g endp,Nat.cast_one]
    exact ok.oriented_mass (fun y _ => (I.degree_small y).trans_le large) mem
  · rfl

def attempt (I : Input n) (s : State (Vertex n)) (b L : ℕ) (a : Index (Vertex n))
    (e : Vertex n × Vertex n) : ℚ :=
  (∑ x ∈ vertices s b, via I s b L a e x) * (1/(copies s b e : ℚ))

theorem attempt_eq (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    {e : Vertex n × Vertex n} (g : e ∈ I.graph) :
    attempt I s b L a e = kept (total (State.pool I.graph s b) (copies s b)) (copies s b e) := by
  let D := total (vertices s b) I.degree
  have h : D = total (State.pool I.graph s b) (copies s b) := by
    have eq : I.degree = valence I.graph := funext fun x => (I.valence_eq x).symm
    unfold D
    rw [eq]
    exact total_eq _ (fun _ h => (I.simple _ h).ne) _ _
  rw [← h,attempt,kept]
  congr 1
  rw [← count_ends s b e (I.simple e g).ne,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [via_eq ok large hx g]
  split <;> simp [D]

theorem uniform_return (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) :
    let E := State.pool I.graph s b
    let p := ∑ e ∈ E, attempt I s b L a e
    (1/2 ≤ p ∧ p ≤ 1) ∧ ∀ e ∈ E, attempt I s b L a e / p = 1/(E.card : ℚ) := by
  intro E p
  have k := edge_sampling (mult := copies s b) live (fun _ h => copies_valid h)
  have eq : p = ∑ e ∈ E, kept (total E (copies s b)) (copies s b e) :=
    sum_congr rfl (fun _ he => attempt_eq ok large (mem_filter.mp he).1)
  rw [eq]
  refine ⟨k.1,fun e he => ?_⟩
  rw [attempt_eq ok large (mem_filter.mp he).1]
  exact k.2 e he

end Spanning.Sampling
