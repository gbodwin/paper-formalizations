import PathDiscrepancy.ColorWork
import PathDiscrepancy.Graphs
import Mathlib.Data.Fintype.Prod

/-! One coloring run on an explicit all-pairs shortest-path table.
Count row filtering and palette passes, with unit-cost membership probes. -/
namespace PathDiscrepancy.Work
open Finset Ordered
variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} {w : V → V → R}

theorem block_bound {ps : List (List V)} (h : Undirected ps.toFinset)
    (Y : Finset V) {k : ℕ} (pos : 0 < k) :
    Cover ps.toFinset Y k (blocks ps Y k) ∧ (blocks ps Y k).card ≤ Y.card := by
  obtain ⟨run,_⟩ := scan_spec (Y := Y) ps pos (Y.card+1) (Nat.lt_succ_self _)
  have cov : Cover ps.toFinset Y k (blocks ps Y k) := (run.valid h pos).1
  exact ⟨cov,(Nat.le_mul_of_pos_right _ pos).trans cov.count⟩

theorem table_work [Fintype V] (T : V → V → List V)
    (sym : ∀ u v, a u v → a v u) (ws : ∀ u v, w u v = w v u)
    (geo : ∀ u v, Geodesic a w (T u v)) {k : ℕ} (pos : 0 < k) :
    let n := Fintype.card V
    let ps := (univ : Finset (V × V)).toList.map (fun e => T e.1 e.2)
    ps.length = n^2 ∧ Undirected ps.toFinset ∧
    (∀ Y : Finset V, filtering ps k (Y.card+1) Y ≤ (n+1)*((n^2+1)*n) ∧
      fullPass Y (blocks ps Y k) (fun b => 2*b.length) ≤ n * (4*n)) ∧
    ∀ E ⊆ Edges.ground ps.toFinset,
      fullPass E (blocks ps univ k) (edgePass E) ≤ n^2 * (4*n) := by
  intro n ps
  have len : ps.length = n^2 := by simp [ps,n,pow_two]
  have rows : ∀ p ∈ ps.toFinset, Geodesic a w p := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact geo _ _
  have hc := common rows (fun _ hp _ hq => symmetric_match (rows _ hp) (rows _ hq) sym ws)
  have sub : ∀ p ∈ ps.toFinset, p.toFinset ⊆ (univ : Finset V) := fun _ _ => subset_univ _
  refine ⟨len,hc,?_,?_⟩
  · intro Y
    obtain ⟨cov,cap⟩ := block_bound hc Y pos
    have size : Y.card ≤ n := card_le_univ _
    refine ⟨?_,(vertex_pass_le cov hc.1).trans (Nat.mul_le_mul size (by omega))⟩
    simpa only [card_univ,len,n] using scan_probes hc.1 sub (subset_univ Y) k
  intro E hE
  obtain ⟨cov,cap⟩ := block_bound hc univ pos
  rw [card_univ] at cap
  exact (edge_pass_le sub E hE cov hc.1).trans
    (by rw [card_univ]; exact Nat.mul_le_mul_left _ (by omega))

end PathDiscrepancy.Work
