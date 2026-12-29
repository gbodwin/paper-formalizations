import LightEFTSpanners.ConnectivityOptimum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A quantifier check for the lower clause of arXiv:2502.10890v3, Theorem 10.
Keep the original EFT, fault budget, minimum and competitive ratio definitions.
This file does not modify the theorem in the corrected manuscript. -/
namespace LightEFTSpanners.StretchObstruction
open SimpleGraph Finset LightSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

/-- Adjoin edges cheaper than the weight of Q divided by the stretch.
All other surviving edges can use a simple path in the surviving Q. -/
theorem cheapAugmentation {G Q : SimpleGraph V} {w : Sym2 V → ℝ}
    {f q : ℕ} {t : ℝ} (hQ : IsFTConnectivityPreserver G Q q)
    (hf : f ≤ q) (hw : ∀ e ∈ G.edgeSet, 0 < w e) (ht : 1 ≤ t)
    (hcount : (Fintype.card (Sym2 V) : ℝ) ≤ t) :
    ∃ H : SimpleGraph V, IsEFTSpanner G H w t f ∧
      competitiveLightness H Q w ≤ 2 := by
  classical
  let W := totalWeight Q w
  let H := G.deleteEdges {e | e ∉ Q.edgeSet ∧ W ≤ t * w e}
  have hHG : H ≤ G := fun _ _ h => h.1
  have hQH : Q ≤ H := by
    intro u v h
    exact deleteEdges_adj.mpr ⟨hQ.1 h, fun hh => hh.1 ((mem_edgeSet Q).mpr h)⟩
  have hQnonneg : ∀ e ∈ Q.edgeFinset, 0 ≤ w e :=
    fun e he => (hw e (edgeSet_mono hQ.1 (mem_edgeFinset.mp he))).le
  have hW : 0 ≤ W := sum_nonneg hQnonneg
  refine ⟨H, ftCovered_edges_spanner hHG ?_, ?_⟩
  · intro e he F hF heF u v huv
    subst e
    by_cases h : s(u,v) ∈ H.edgeSet
    · have hadj := (mem_edgeSet (afterFaults H F)).mp
        ((mem_afterFaults H F _).mpr ⟨h,heF⟩)
      refine ⟨hadj.toWalk, ?_⟩
      simp only [SimpleGraph.Adj.toWalk, walkWeight_cons, walkWeight_nil, add_zero]
      exact le_mul_of_one_le_left (hw _ he).le ht
    have hd : s(u,v) ∉ Q.edgeSet ∧ W ≤ t * w s(u,v) := by
      by_contra hc
      exact h ((mem_edgeSet H).mpr (deleteEdges_adj.mpr ⟨(mem_edgeSet G).mp he, hc⟩))
    have hr := hQ.missing_edge_connected ((mem_edgeSet G).mp he)
      (fun ha => hd.1 ((mem_edgeSet Q).mpr ha)) F (hF.trans hf)
    obtain ⟨p,hp⟩ := hr.exists_isPath
    refine ⟨p.mapLe (afterFaults_mono hQH F), ?_⟩
    rw [walkWeight_mapLe, walkWeight, ← List.sum_toFinset _ hp.isTrail.edges_nodup]
    apply le_trans _ hd.2
    apply sum_le_sum_of_subset_of_nonneg _ (fun e hmem _ => hQnonneg e hmem)
    intro e hmem
    exact mem_edgeFinset.mpr ((mem_afterFaults Q F e).mp
      (p.edges_subset_edgeSet (List.mem_toFinset.mp hmem))).1
  · let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
    let S := H.edgeFinset \ Q.edgeFinset
    have hcard : (S.card : ℝ) ≤ t :=
      le_trans (by exact_mod_cast card_le_univ S : (S.card : ℝ) ≤ Fintype.card (Sym2 V)) hcount
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hsum : ∑ e ∈ S, w e ≤ W := by
      apply le_of_mul_le_mul_left _ ht'
      rw [mul_sum]
      calc
        _ ≤ ∑ _e ∈ S, W := by
          apply sum_le_sum
          intro e he
          obtain ⟨heH,heQ⟩ := mem_sdiff.mp he
          have hm := mem_edgeFinset.mp heH
          change e ∈ (G.deleteEdges _).edgeSet at hm
          rw [edgeSet_deleteEdges] at hm
          exact le_of_not_ge (fun h => hm.2 ⟨fun hq => heQ (mem_edgeFinset.mpr hq), h⟩)
        _ = (S.card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
        _ ≤ t * W := mul_le_mul_of_nonneg_right hcard hW
    have hadd : (∑ e ∈ S, w e) + W = totalWeight H w :=
      sum_sdiff (edgeFinset_mono hQH) (f := w)
    change totalWeight H w / W ≤ 2
    rcases hW.eq_or_lt with hzero | hpos
    · rw [← hzero, div_zero]
      exact zero_le_two
    · apply (div_le_iff₀ hpos).mpr
      linarith

/-- Already at f = k = 1, every proposed positive linear coefficient fails
at some order above any requested onset and some positive epsilon. -/
theorem no_uniform_linear_lower (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ∃ eps : ℝ, 0 < eps ∧
      ∀ (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ),
        (∀ e ∈ G.edgeSet, 0 < w e) →
        ∃ H Q : SimpleGraph (Fin n), IsEFTSpanner G H w (1+eps) 1 ∧
          IsMinimumFTPreserver G Q w 1 ∧ competitiveLightness H Q w < C * n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / C)
  let n := m + N + 2
  let a : ℝ := Fintype.card (Sym2 (Fin n))
  have ha : 0 ≤ a := Nat.cast_nonneg _
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, a+1, by linarith, ?_⟩
  intro G w hw
  obtain ⟨Q,hQ⟩ := exists_minimum_preserver G w 1
  obtain ⟨H,hH,hbound⟩ := cheapAugmentation (t := 1+(a+1)) hQ.1 le_rfl hw
    (by linarith) (show a ≤ 1+(a+1) by linarith)
  refine ⟨H,Q,hH,hQ,hbound.trans_lt ?_⟩
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by dsimp [n]; omega)
  rw [mul_comm]
  exact (div_lt_iff₀ hC).mp (hm.trans_le hmn)

end LightEFTSpanners.StretchObstruction
