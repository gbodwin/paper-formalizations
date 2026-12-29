import PathDiscrepancy.WordRows
import PathDiscrepancy.GraphTrials

/-! Same graph hypotheses, failure cardinalities, and row order as
graph_trials, using signed word preprocessing with a returned bill. -/
namespace PathDiscrepancy.Search.Word
open Finset Ordered
universe u
variable {V : Type u} {R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} [DecidableRel a] {w : V → V → R}
  {L : List V} {k g : ℕ}

theorem word_trials {b : ℕ} {r : R} {z : V → V → ℤ}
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
        (fun b p => linearAnswer Y p.toFinset (vertexColor C Y b)) (4*k*r)).card ≤
          2^(C.disjSum Y).card) ∧
    ∀ E ⊆ Edges.ground ps.toFinset, let C := blocks ps L.toFinset k
      (C.disjSum E).card ≤ k + E.card ∧
      n^c * (failures (C.disjSum E) ps.toFinset
        (fun b p => linearAnswer E (Edges.row p) (Edges.edgeColor C E b)) (8*k*r)).card ≤
          2^(C.disjSum E).card := by
  dsimp only
  rw [run_eq price repr scale]
  simp only [pair_eq price repr scale]
  exact ⟨all_le,graph_trials tail all nd nn exists_unique sym ws log pos size c⟩

end PathDiscrepancy.Search.Word
