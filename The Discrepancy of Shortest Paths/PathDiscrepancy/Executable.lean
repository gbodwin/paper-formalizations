import PathDiscrepancy.WordCost

/-! End-to-end row computation and trial distributions for the list
implementation on integer-representable inputs. -/
namespace PathDiscrepancy.Search.Word
open Work
open Finset Ordered
universe u
variable {V : Type u} {R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} [DecidableRel a] {w : V → V → R}
  {L : List V} {k g : ℕ}

theorem list_trials {b : ℕ} {r : R} {z : V → V → ℤ}
    (price : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (tail : UniformTail.{u}) (all : ∀ v, v ∈ L) (nd : L.Nodup)
    (nn : NoNegative a w) (exists_unique : ∀ x y, ∃ q, uniqueSimple a w x y q)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x)
    (log : L.length ≤ 2^g) (pos : 0 < k) (size : L.length ≤ k*k) (c : ℕ) :
    let n := L.length
    let out := run a (encode (width n b) z) L
    let ps := out.1
    let r := (2+c)*g+1
    out.2 ≤ n*(n*perPair n) ∧
    (∀ x y, uniqueSimple a w x y (pair a (encode (width n b) z) L x y).1) ∧
    ps.length = n^2 ∧
    (∀ Y : Finset V, let C := blocks ps Y k
      (C.disjSum Y).card ≤ k + Y.card ∧
      n^c * (failures (C.disjSum Y) ps.toFinset
        (fun b p => linearAnswer Y p.toFinset (fun x => (vertexBit ps Y k (extendSeed _ b) x).1)) (4*k*r)).card ≤
          2^(C.disjSum Y).card) ∧
    ∀ E ⊆ Edges.ground ps.toFinset, let C := blocks ps L.toFinset k
      (C.disjSum E).card ≤ k + E.card ∧
      n^c * (failures (C.disjSum E) ps.toFinset
        (fun b p => linearAnswer E (Edges.row p) (fun x => (edgeBit ps L.toFinset k E (extendSeed _ b) x).1)) (8*k*r)).card ≤
          2^(C.disjSum E).card := by
  dsimp only
  simp only [vertex_bit,edge_bit]
  exact word_trials price repr scale tail all nd nn exists_unique sym ws log pos size c

theorem list_runtime {b : ℕ} {r : R} {z : V → V → ℤ}
    (price : 0 < r) (repr : ∀ x y, (z x y : R) = r*w x y)
    (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (all : ∀ v, v ∈ L) (nd : L.Nodup)
    (nn : NoNegative a w) (exists_unique : ∀ x y, ∃ q, uniqueSimple a w x y q)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x) (pos : 0 < k) :
    let n := L.length
    let out := run a (encode (width n b) z) L
    let ps := out.1
    (∀ (Y : Finset V) (coin : List V ⊕ V → Bool),
      out.2 + extractBill ps Y k + (∑ x ∈ Y, (vertexBit ps Y k coin x).2) ≤ trialCap n) ∧
    ∀ E ⊆ Edges.ground ps.toFinset, ∀ (coin : List V ⊕ Sym2 V → Bool),
      out.2 + extractBill ps L.toFinset k +
        (∑ x ∈ E, (edgeBit ps L.toFinset k E coin x).2) ≤ trialCap n := by
  dsimp only
  rw [run_eq price repr scale]
  obtain ⟨_,_,hc⟩ := correct all nn exists_unique sym ws
  have len := row_count a w L
  have card := List.toFinset_card_of_nodup nd
  have sub (X : Finset V) : X ⊆ L.toFinset := fun x _ => List.mem_toFinset.mpr (all x)
  have inside : ∀ p ∈ (rows a w L).toFinset, p.toFinset ⊆ L.toFinset := fun _ _ => sub _
  exact ⟨fun Y coin => vertex_limit hc len _ card inside Y (sub Y) pos coin all_le,
    fun E hE coin => edge_limit hc len _ card inside E hE pos coin all_le⟩

end PathDiscrepancy.Search.Word
