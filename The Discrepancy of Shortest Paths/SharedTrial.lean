import PathDiscrepancy.Executable

namespace PathDiscrepancy.Work.Shared
open Finset
variable {V X : Type*} [DecidableEq V] [DecidableEq X]

/-- One extraction for the entire input list. The seed table is supplied externally. -/
def batch (ps : List (List V)) (Y : Finset V) (k : ℕ) (cols phase : List V → List X)
    (coin : List V ⊕ X → Bool) (xs : List X) : List (Bool × ℕ) :=
  let B := orderedBlocks ps Y k
  xs.map (readBit B cols phase coin)

/-- Charge extraction once and then read the returned probe counts. -/
def charge (pre : ℕ) (ps : List (List V)) (Y : Finset V) (k : ℕ)
    (out : List (Bool × ℕ)) :=
  pre + extractBill ps Y k + (out.map Prod.snd).sum

theorem batch_exact (pre : ℕ) (ps : List (List V)) (Y : Finset V) (k : ℕ)
    (cols phase : List V → List X) (coin : List V ⊕ X → Bool) (xs : List X)
    (nd : xs.Nodup) :
    let read := readBit (orderedBlocks ps Y k) cols phase coin
    let out := batch ps Y k cols phase coin xs
    out.map Prod.fst = xs.map (fun x => (read x).1) ∧
    charge pre ps Y k out = pre + extractBill ps Y k +
      ∑ x ∈ xs.toFinset, (read x).2 := by
  dsimp only [charge,batch]
  rw [List.map_map,List.map_map,List.sum_toFinset _ nd]
  exact ⟨rfl,rfl⟩

theorem vertex (pre n k : ℕ) (ps : List (List V)) (xs : List V)
    (coin : List V ⊕ V → Bool) (nd : xs.Nodup)
    (bill : pre + extractBill ps xs.toFinset k +
      (∑ x ∈ xs.toFinset, (vertexBit ps xs.toFinset k coin x).2) ≤ trialCap n) :
    let out := batch ps xs.toFinset k id id coin xs
    out.map Prod.fst = xs.map (fun x => (vertexBit ps xs.toFinset k coin x).1) ∧
    charge pre ps xs.toFinset k out ≤ trialCap n := by
  have h := batch_exact pre ps xs.toFinset k id id coin xs nd
  exact ⟨h.1,h.2.trans_le bill⟩

theorem edge (pre n k : ℕ) (ps : List (List V)) (U : Finset V)
    (xs : List (Sym2 V)) (coin : List V ⊕ Sym2 V → Bool) (nd : xs.Nodup)
    (bill : pre + extractBill ps U k +
      (∑ x ∈ xs.toFinset, (edgeBit ps U k xs.toFinset coin x).2) ≤ trialCap n) :
    let out := batch ps U k Edges.edges (fun b => retain xs.toFinset (Edges.edges b)) coin xs
    out.map Prod.fst = xs.map (fun x => (edgeBit ps U k xs.toFinset coin x).1) ∧
    charge pre ps U k out ≤ trialCap n := by
  have h := batch_exact pre ps U k Edges.edges (fun b => retain xs.toFinset (Edges.edges b)) coin xs nd
  exact ⟨h.1,h.2.trans_le bill⟩

#print axioms vertex
#print axioms edge
end PathDiscrepancy.Work.Shared

