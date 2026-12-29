import PathDiscrepancy.Preprocess
import PathDiscrepancy.TableWork

/-! Theorem 1.5. Both trials run on the output from the original weighted
graph. The uniqueness hypothesis refers only to simple paths. -/
namespace PathDiscrepancy.Search
open Finset Ordered
universe u
variable {V : Type u} {R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} [DecidableRel a] {w : V → V → R}
  {L : List V} {k g : ℕ}

theorem graph_trials (tail : UniformTail.{u}) (all : ∀ v, v ∈ L) (nd : L.Nodup)
    (nn : NoNegative a w) (exists_unique : ∀ x y, ∃ q, uniqueSimple a w x y q)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x)
    (log : L.length ≤ 2^g) (pos : 0 < k) (size : L.length ≤ k*k) (c : ℕ) :
    let n := L.length
    let ps := rows a w L
    let r := (2+c)*g+1
    (∀ x y, uniqueSimple a w x y (path a w L x y)) ∧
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
  intro n ps r
  have len : ps.length = n^2 := row_count a w L
  have eq : L.toFinset.card = n := List.toFinset_card_of_nodup nd
  have poly : ps.toFinset.card ≤ L.toFinset.card^2 := by
    rw [eq,← len]
    exact List.toFinset_card_le _
  have inside : ∀ Y : Finset V, Y ⊆ L.toFinset :=
    fun _ x _ => List.mem_toFinset.mpr (all x)
  obtain ⟨hp,_,hc⟩ := correct all nn exists_unique sym ws
  have lg : L.toFinset.card ≤ 2^g := eq.le.trans log
  have sz : L.toFinset.card ≤ k*k := eq.le.trans size
  refine ⟨hp,len,?_,?_⟩
  · intro Y
    have h := (vertex_algorithm tail hc lg poly c pos sz (inside Y)).2
    rw [eq] at h
    exact h
  intro E sub
  have h := (edge_algorithm tail hc (fun q _ => inside q.toFinset) lg poly c pos sz E sub).2
  rw [eq] at h
  exact h

end PathDiscrepancy.Search
