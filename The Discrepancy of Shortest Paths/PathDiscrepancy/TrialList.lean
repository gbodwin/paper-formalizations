import PathDiscrepancy.PaletteList

namespace PathDiscrepancy.Work
open Finset
variable {V : Type*} [DecidableEq V]
variable {ps : List (List V)} {k : ℕ}

def perColumn (n : ℕ) := (n+1) * (1+3*n) + 1

def vertexBit (ps : List (List V)) (Y : Finset V) (k : ℕ)
    (coin : List V ⊕ V → Bool) (x : V) :=
  readBit (orderedBlocks ps Y k) id id coin x

def edgeBit (ps : List (List V)) (Y : Finset V) (k : ℕ) (E : Finset (Sym2 V))
    (coin : List V ⊕ Sym2 V → Bool) (x : Sym2 V) :=
  readBit (orderedBlocks ps Y k) Edges.edges (fun b => retain E (Edges.edges b)) coin x

theorem vertex_bit (Y : Finset V) (b : Seed ((blocks ps Y k).disjSum Y)) (x : V) :
    (vertexBit ps Y k (extendSeed _ b) x).1 = vertexColor (blocks ps Y k) Y b x := by
  unfold vertexBit
  rw [read_eq,block_set]
  rfl

theorem edge_bit (Y : Finset V) (E : Finset (Sym2 V))
    (b : Seed ((blocks ps Y k).disjSum E)) (x : Sym2 V) :
    (edgeBit ps Y k E (extendSeed _ b) x).1 = Edges.edgeColor (blocks ps Y k) E b x := by
  unfold edgeBit
  rw [read_eq,block_set]
  rfl

theorem vertex_charge (hc : Undirected ps.toFinset) (Y : Finset V) (pos : 0 < k)
    (coin : List V ⊕ V → Bool) (x : V) :
    (vertexBit ps Y k coin x).2 ≤ perColumn Y.card := by
  have s := block_size hc Y pos
  have b := visit_bound (orderedBlocks ps Y k) id id coin x (n := Y.card)
    (fun v m => ⟨s v m,s v m⟩)
  exact Nat.succ_le_succ (b.trans (Nat.mul_le_mul_right _ (emit_eq ps k (Y.card+1) Y).2))

theorem edge_charge (hc : Undirected ps.toFinset) (Y : Finset V) (pos : 0 < k)
    (E : Finset (Sym2 V)) (coin : List V ⊕ Sym2 V → Bool) (x : Sym2 V) :
    (edgeBit ps Y k E coin x).2 ≤ perColumn Y.card := by
  have s := block_size hc Y pos
  have size : ∀ v ∈ orderedBlocks ps Y k, (Edges.edges v).length ≤ Y.card ∧
      (retain E (Edges.edges v)).length ≤ Y.card := by
    intro v m
    have p : (Edges.edges v).length ≤ Y.card := by
      rw [Edges.edges,List.length_map]
      exact (pairs_length v).trans (s v m)
    exact ⟨p,(List.length_filter_le _ _).trans p⟩
  have b := visit_bound (orderedBlocks ps Y k) Edges.edges
    (fun v => retain E (Edges.edges v)) coin x size
  exact Nat.succ_le_succ (b.trans (Nat.mul_le_mul_right _ (emit_eq ps k (Y.card+1) Y).2))

end PathDiscrepancy.Work
