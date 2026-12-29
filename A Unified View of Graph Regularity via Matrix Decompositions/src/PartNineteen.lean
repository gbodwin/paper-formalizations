import PartProgram
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
theorem nineteen (a u : ℕ) :
    ∃ j : ℕ, ∀ {n b : ℕ} (A : QMat n) (d : Fin n → ℕ) (F : Solver) (L : DenseOptimizer n),
      LP.Input A b → (∀ p, 0 ≤ A p) →
      Accept F L A d (Select.precision n b (W d)) (size n b (W d) a) (size n b (W d) u) →
      LP.OutputBound (asLP L) (b+2*W d+1) (size n b (W d) a) → LP.Exact (asLP L) →
      if W d = 0 then
        (solve F).Runs (size n b (W d) j) (data b A d) (out b A d none) ∧ ∀ S, volN d S = 0
      else ∃ D : Pair n,
        (solve F).Runs (size n b (W d) j) (data b A d) (out b A d (some D)) ∧
        0 < volN d D.1 ∧ 0 < volN d D.2 ∧
        ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
          |Layers.ratio (PositiveSelector.matrix A) (PositiveSelector.costs d) C| ≤
            |Layers.ratio (PositiveSelector.matrix A) (PositiveSelector.costs d) D| := by
  obtain ⟨j,hj⟩ := polynomial a u
  refine ⟨j,?_⟩
  intro n b A d F L ha hn hf hs hl
  have z := (solveT ha hn hf hs).mono (hj n b (W d))
  split
  next hw =>
    obtain ⟨e,g⟩ := zero_total (LP.adapter (asLP L)) A d hw
    rw [e] at z
    exact ⟨z,g⟩
  next hw =>
    obtain ⟨D,e,t⟩ := PositiveSelector.absolute hn (LP.solves hl A d) (Nat.pos_of_ne_zero hw)
    rw [e] at z
    exact ⟨D,z,t⟩
end GraphRegularity.Gate.Trial.Partition.Linear
