import FinalTape
import Handoff
namespace ShortcutRAM.Components
open GreedyShortcuts ChainCoverFlow ChainCoverFlow.SparseInput DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n ell a b : ℕ} {es ds : List (ℕ × ℕ)} {s t : Fin n} {xs : List ℕ}

open WordRAM WordCodec PriceInput

theorem prepend_span {B : Labels} {k x : ℕ} (a : B k=x) (u : Span B (k+1) xs) :
    Span B k (x::xs) := by
  intro i hi
  cases i with
  | zero => exact a
  | succ i =>
    rw [show k+(i+1)=k+1+i by omega]
    exact u i (by simpa using hi)

theorem copy_source {m : Mem} (src : Source n ell ds (rd m 13)) :
    tape m = nativeCoverInput n ell ds := by
  rw [tape,src.2.2.1]
  change _ = n::ell::ds.length::flatList ds
  have u : Span (rd m 13) 0 (n::ell::ds.length::flatList ds) :=
    prepend_span src.1 (prepend_span src.2.1 (prepend_span src.2.2.1 src.2.2.2))
  apply List.ext_getElem
  · simp;omega
  intro i _ h
  rw [List.getElem_map,List.getElem_range]
  simpa only [zero_add] using u i h

theorem directed_contract (ok : InRange n es) (hl : ell≤n) :
    Contract n ell es (transform n ell es.toArray).1 := by
  obtain ⟨ds,valid,lim,src,lines⟩ := adapter (es:=es) (n:=n) ok hl
  exact ⟨ds,valid,lim,copy_source src,lines⟩

/-- Lemma 5.6 on arbitrary directed records, using [16] as an explicit premise. -/
theorem directed_almostLinear (flow : MinCostFlow.MinCostFlowStatement) :
    ∃ (solver : WordRAMCostedSolver) (W : ℕ → ℕ), AlmostLinearWork W ∧
    ∀ n ell es, InRange n es → 0 < ell → ell ≤ n →
      ∃ out work, Via solver n ell es out work ∧ out.Realizes es n ell ∧ work ≤ W es.length := by
  obtain ⟨solver,W,h,run⟩ := compose flow
  exact ⟨solver,W,h,fun n ell es ok pos le => run n ell es ok pos le (directed_contract ok le)⟩

end ShortcutRAM.Components
