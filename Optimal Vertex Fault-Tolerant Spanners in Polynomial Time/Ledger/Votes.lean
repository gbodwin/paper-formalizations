import Ledger.Copies
import PolynomialVFT.Paper
noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Use the same retained subgraph as Count.kept_bound, stopping before
the Moore inequality. It supplies the base for a forced lower witness. -/
theorem retained (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V)
    (k : ℕ) (hk : 1 ≤ k) (S : Finset V) :
    ∃ J : SimpleGraph (S : Set V), rigid J (2*k-1) ∧
       J.edgeFinset.card = (kept T (2*k-1) S (greedyInput G w)).card := by
  let E := kept T (2*k-1) S (greedyInput G w)
  let H := edgeGraph E
  let J := prunedGraph H (S : Set V) ((∅ : Finset (V × Sym2 V)) : Set (V × Sym2 V))
  have heq : H.edgeFinset = E := by
    ext e
    rw [mem_edgeFinset, show H = edgeGraph E from rfl,mem_edgeGraph]
    exact and_iff_left_of_imp fun he => G.not_isDiag_of_mem_edgeFinset
      (mem_edgeFinset.mpr (input_mem (mem_filter.mp he).1))
  have hcard : J.edgeFinset.card = E.card := by
    have h := card_pruned_edgeFinset H ∅ S
    rw [heq] at h
    have hr : retainedEdges E ∅ S = E := by
      ext e
      rw [mem_retainedEdges]
      exact ⟨fun h => h.1,fun h => ⟨h,(mem_filter.mp h).2.1,by simp⟩⟩
    rw [hr] at h
    exact h
  have hg : HighGirth H (2*k) := by
    have h := kept_girth T (2*k-1) S (greedyInput G w)
    rw [show 2*k-1+1 = 2*k by omega] at h
    exact h
  have hj : HighGirth J (2*k) := by
    have h : J = H.induce (S : Set V) := by
      ext x y
      simp [J,prunedGraph]
    rw [h]
    exact hg.induce _
  refine ⟨J,rigid_of_girth ?_,hcard⟩
  rw [show 2*k-1+1=2*k by omega]
  exact hj

theorem votes {I : Type} [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : Test V) (k f A B : ℕ)
    (hk : 1 ≤ k) (ha : 2 ≤ A) (S : I → Finset V)
    (hs : ∀ i, f * (S i).card ≤ A * Fintype.card V)
    (h : ∀ e ∈ run T (greedyInput G w), Fintype.card I ≤ B*f^2 *
      (univ.filter fun i => Votes (2*k-1) (S i) (before T e (greedyInput G w)) e).card) :
    competitive (Fintype.card V) (2*k-1) f (output G w T).edgeFinset.card (B*(2*A)^2) := by
  rw [label_eq]
  obtain ⟨i,hi⟩ := double_count _ (fun e i => Votes (2*k-1) (S i)
    (before T e (greedyInput G w)) e) _ h
  obtain ⟨J,hg,hc⟩ := retained G w T k hk (S i)
  apply compare hg ha
  · simpa using (card_le_univ (S i))
  · simpa using hs i
  · rw [hc]
    exact hi

end PolynomialVFT.Ledger
