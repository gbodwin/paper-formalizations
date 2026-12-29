import Spanning.BitOracle

namespace Spanning.Random
open Finset
variable {n k : ℕ} {A : Type} [Fintype A] [Nonempty A]

/-- One matrix lookup after a run of the same preprocessing tree. -/
def askPair (u v : Vertex n) : {k : ℕ} → Tree n (Option (Result n)) k → Tree n Bool (k+1)
| _, .done none => .done false
| _, .done (some x) => .call (.matrix u v) fun z =>
    .done (decide (z = 1) && (x.code.promised u v).1)
| _+1, .call p next => .call p fun z => askPair u v (next z)

theorem askPair_eq (u v : Vertex n) (I : Input n) (T : Tree n (Option (Result n)) k)
    {x : Result n} (ok : (T.run I).1 = some x) :
    ((askPair u v T).run I).1 = (x.code.ordinary I u v).1 := by
  induction T with
  | done y =>
    change y = some x at ok
    subst y
    simp only [askPair,Tree.run,Input.reply,RAM.Local.ordinary]
    have h : ∀ b : Bool, decide (b.toNat = 1) = b := by decide
    exact congrArg (fun q => q && (x.code.promised u v).1) (h _)
  | call p next ih =>
    rw [askPair,Tree.run]
    exact ih _ ok

variable {K : Type} [Field K] [LinearOrder K]

def AllPairs (I : Input n) (ε : K) (Q : Vertex n → Vertex n → Tree n Bool k) :=
  ∃ G, Spans I.graph G ∧ (G.card : K) ≤ (1+ε)*n ∧
    ∀ u v, ((Q u v).run I).1 = true ↔ key u v ∈ G

theorem answer_all (I : Input n) (ε : K) (D U B : ℕ) (T : Tree n (Option (Result n)) k)
    (ok : ¬error I ε D U B (T.run I).1) :
    AllPairs I ε (fun u v => askPair u v T) := by
  cases h : (T.run I).1 with
  | none => rw [h] at ok; exact False.elim (ok trivial)
  | some x =>
    rw [h,error] at ok
    obtain ⟨_,_,_,G,s,z,q,_⟩ := not_not.mp ok
    exact ⟨G,s,z,fun u v => (askPair_eq u v I T h) ▸ (q u v).1⟩

end Spanning.Random
