import Spanning.CloudBridge

namespace Spanning.Lower.Exposure
open Finset

abbrev Board (b : ℕ) (V : Type) (s : ℕ) := Fin b → World V s

/-- Port pairs are directed. Exactly two directions can name each output
edge. The preprocessing simulation uses the owner of a probe's source row. -/
structure Blocks (n b : ℕ) (V : Type) [Fintype V] (s h : ℕ) where
  input : Board b V s → Input n
  row : Probe n → Fin b × V
  local_read : ∀ (X Y : Board b V s) (p : Probe n),
    (X (row p).1).M.row (row p).2 = (Y (row p).1).M.row (row p).2 →
    (input X).reply p = (input Y).reply p
  edge : Fin b → PortPair V s → PortPair V s → Vertex n × Vertex n
  sparse : ∀ X : Board b V s, ∀ H : Graph (Vertex n),
    (univ.filter fun z : Fin b × PortPair V s =>
      let e := edge z.1 z.2 (reply z.2 (X z.1))
      key e.1 e.2 ∈ H).card ≤ 2*H.card
  bridge : ∀ (X : Board b V s) (j : Fin b) (a r : PortPair V s),
    X j ∈ law a r h true → ∃ c : Vertex n → Bool,
    cross (input X).graph c = {key (edge j a r).1 (edge j a r).2}

namespace Blocks
variable {n b s h p q : ℕ} {V : Type} [Fintype V] {A : Type}
    (D : Blocks n b V s h) (X : Board b V s)

def seen : {t : ℕ} → Tree n A t → Finset (Fin b)
| _, .done _ => ∅
| _, .call a f => insert (D.row a).1 (seen (f ((D.input X).reply a)))

theorem few (T : Tree n A p) : (D.seen X T).card ≤ p := by
  induction T with
  | done => simp [seen]
  | call a f ih =>
    rw [seen]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _))

theorem freeze (T : Tree n A p) (j : Fin b) (u : j ∉ D.seen X T) (w : World V s) :
    T.run (D.input (Function.update X j w)) = T.run (D.input X) := by
  induction T with
  | done => rfl
  | call a f ih =>
    rw [seen,mem_insert,not_or] at u
    have eq := D.local_read (Function.update X j w) X a
      (by rw [Function.update_of_ne (Ne.symm u.1)])
    simp only [Tree.run,eq,ih _ u.2]

end Blocks
end Spanning.Lower.Exposure
