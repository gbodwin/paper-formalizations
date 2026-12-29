import SharedTrial

/- Connect the batch implementation to the exact CP15 preprocessing theorem. -/
namespace PathDiscrepancy.Search.Word
open Work Finset Ordered
universe u
variable {V : Type u} {R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} [DecidableRel a] {w : V → V → R}
  {L : List V} {k : ℕ}

theorem shared_runtime {b : ℕ} {r : R} {z : V → V → ℤ}
    (price : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (all : ∀ v, v ∈ L) (nd : L.Nodup)
    (nn : NoNegative a w) (exists_unique : ∀ x y, ∃ q, uniqueSimple a w x y q)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x) (pos : 0 < k) :
    let n := L.length
    let out := run a (encode (width n b) z) L
    let ps := out.1
    (∀ (xs : List V) (coin : List V ⊕ V → Bool), xs.Nodup →
      let bits := Shared.batch ps xs.toFinset k id id coin xs
      bits.map Prod.fst = xs.map (fun x => (vertexBit ps xs.toFinset k coin x).1) ∧
      Shared.charge out.2 ps xs.toFinset k bits ≤ trialCap n) ∧
    ∀ (xs : List (Sym2 V)) (coin : List V ⊕ Sym2 V → Bool), xs.Nodup →
      xs.toFinset ⊆ Edges.ground ps.toFinset →
      let bits := Shared.batch ps L.toFinset k Edges.edges
        (fun t => retain xs.toFinset (Edges.edges t)) coin xs
      bits.map Prod.fst = xs.map (fun x => (edgeBit ps L.toFinset k xs.toFinset coin x).1) ∧
      Shared.charge out.2 ps L.toFinset k bits ≤ trialCap n := by
  obtain ⟨vert,edge⟩ := list_runtime price repr scale all nd nn exists_unique sym ws pos
  exact ⟨fun xs coin h => Shared.vertex _ _ _ _ xs coin h (vert _ coin),
    fun xs coin h sub => Shared.edge _ _ _ _ _ xs coin h (edge _ sub coin)⟩

#print axioms shared_runtime
end PathDiscrepancy.Search.Word
