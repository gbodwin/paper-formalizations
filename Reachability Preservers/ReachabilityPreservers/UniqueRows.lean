import ReachabilityPreservers.SparseCert
namespace ReachabilityPreservers.MDGC
variable {V : Type*} [LinearOrder V] [Fintype V] {t : Tree V} {Q : Graph V}
namespace Sep

/-- Distinct as functions on every capacity vector, even with coincident labels. -/
theorem unique_loop (yes : ∃ u, Feasible t u Q) (k : ℕ) (s : List (CutPlan V))
    (sub : s ⊆ choices t (Network.edges Q)) (d : (s.map (cutRow t Q)).Nodup) :
    ((loop t Q k s).active.map (cutRow t Q)).Nodup := by
  induction k generalizing s with
  | zero => exact d
  | succ k ih =>
    rw [loop]
    split
    · exact d
    next e =>
      let x := (restricted t Q s).solve.x
      let b := (oracle t Q x).plan
      have n : cutRow t Q b ∉ s.map (cutRow t Q) := by
        intro m
        obtain ⟨a,p,h⟩ := List.mem_map.mp m
        have g : 0 ≤ cutRow t Q a x := (Run.Problem.solved (ready yes sub)).1.2 _ p
        rw [h] at g
        exact e (sub_nonneg.mp ((spec t Q x).2.2.2.2 x ▸ g))
      exact ih (b::s) (List.cons_subset.mpr ⟨(spec t Q x).2.2.1,sub⟩)
        (List.nodup_cons.mpr ⟨n,d⟩)

theorem unique_rows (t : Tree V) (Q : Graph V) (fixed : shape t = t) (ok : 1 ≤ funds t Q) :
    ((run t Q).active.map (cutRow t Q)).Nodup :=
  unique_loop ((can_tree fixed).mpr ok) _ [] (by simp) (by simp)
end Sep

namespace Sparse
/-- One computed price table certifies every minimizer of this compact instance. -/
theorem universal (t : Tree V) (Q : Graph V) (fixed : shape t = t) (ok : 1 ≤ funds t Q)
    (x : Assignment V) :
    verify t Q x (issue t Q).2 = true ↔
      check x (rows t Q) = true ∧
      ∀ y, check y (rows t Q) = true → objective t x ≤ objective t y := by
  refine ⟨fun h => (optimal_iff _ _ _ fixed).mp ⟨_,h⟩,?_⟩
  rintro ⟨f,b⟩
  have y := issued t Q fixed ok
  obtain ⟨g,a⟩ := (optimal_iff t Q (issue t Q).1 fixed).mp ⟨_,y⟩
  have e := le_antisymm (b _ g) (a _ f)
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at y ⊢
  exact ⟨f,y.2.1,e.trans y.2.2⟩
end Sparse
end ReachabilityPreservers.MDGC
