import RestorableShortestPaths.Refinement27
import Checks27

namespace IndependentAudit.Full27
open RestorableShortestPaths DirectedLayer AppendixTree AppendixTree.Lower
open SymmetricWeights Refinement27

/-- Read both lower bounds on the actual unweighted overlays, and the
strict directed optimum under the very same symmetric score. -/
theorem extract (n σ f : Nat) (hn : 2 ≤ n) (hs : σ ≤ n) :
    let A := 2^f
    let K := multiplier f
    ∃ (V : Type) (_inst : Fintype V) (_de : DecidableEq V) (G : Graph V)
      (h : V → Nat) (S : Finset V) (ρ π : Family V) (w : Arc V → Int),
      Fintype.card V = n ∧ S.card = σ ∧ Graded G h ∧
      RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ SetIndexed G f ρ ∧
      (∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F)) ∧
      (∀ a, w a.swap = w a) ∧ Generates G f w ρ ∧
      Properties G h f π ∧
      (∀ F, Legal G h F → F.length ≤ f → ∀ s t q, Path G h F s t q → q ≠ π F s t →
        cost w (π F s t) < cost w q) ∧
      let H := graphOf (overlay G ρ f S)
      let D := arcs G h f π S
      Preserver G H S Finset.univ f ∧ Preserves G h f S D ∧
      n^(2*A-1)*σ ≤ (K*(edges H).card)^A ∧ n^(2*A-1)*σ ≤ (K*D.card)^A := by
  intro A K
  obtain ⟨m,⟨ds,k,χ,S,E,ρ,hsize,hS,_,hg,hr,hst,hc,hi,hy,hp,hem,pr,ps,ham⟩,bound⟩ :=
    theorem27 hn hs f
  refine ⟨Point ds k χ,inferInstance,inferInstance,graph ds k χ,level,S,ρ,select _ level ρ,
    weights (cap ds k χ) penalty E,hsize,hS,fun ha => step_level ha,hr,hst,hc,hi,hy,
    ?_,hg,pr,?_,hp,ps,bound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hem) _),
    bound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ham) _)⟩
  · intro a; simp [weights,tie,pen_sym,tag_swap]
  · intro F hl hb s t q hq hne
    exact directed_min hg hl hb ⟨q,hq⟩ q hq hne

theorem scale_pos (f : Nat) : 0 < multiplier f := by
  unfold multiplier loss
  positivity

theorem real_bound (n σ f m : Nat) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxn : x ^ (2 ^ f : Nat) = (n : ℝ) ^ (2 * 2 ^ f - 1 : Nat))
    (hys : y ^ (2 ^ f : Nat) = (σ : ℝ)) :
    n^(2*2^f-1)*σ ≤ (multiplier f*m)^(2^f) ↔ x*y ≤ ((multiplier f*m : Nat) : ℝ) := by
  simpa only [multiplier,LowerModels.Big,Nat.mul_assoc] using LowerModels.real_scale f n σ (loss f*m) hx hy hxn hys

theorem positive_output (n σ f m : Nat) (hn : 2 ≤ n) (hσ : 1 ≤ σ)
    (h : n^(2*2^f-1)*σ ≤ (multiplier f*m)^(2^f)) : 0 < m := by
  by_contra! hm
  have hz : m = 0 := by omega
  rw [hz,Nat.mul_zero,Nat.zero_pow (Nat.two_pow_pos f)] at h
  exact (not_le_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) hσ)) h

theorem no_sources (n f : Nat) (hn : 2 ≤ n) : ∃ b, Both n 0 f b ∧ b=0 := by
  obtain ⟨b,h,_⟩ := theorem27 hn (Nat.zero_le n) f
  refine ⟨b,h,?_⟩
  obtain ⟨ds,k,χ,S,E,ρ,_,hS,_,_,_,_,_,_,_,_,_,_,_,hD⟩ := h
  have empty : arcs (graph ds k χ) level f (select (graph ds k χ) level ρ) S = ∅ := by
    ext a
    simp [mem_arcs,Finset.card_eq_zero.mp hS]
  rw [empty,Finset.card_empty] at hD
  exact Nat.eq_zero_of_le_zero hD

theorem all_sources_no_faults (n : Nat) (hn : 2 ≤ n) :
    ∃ b, Both n n 0 b ∧ 0 < b ∧ n*n ≤ 32*b := by
  obtain ⟨b,h,rate⟩ := theorem27 hn (le_refl n) 0
  refine ⟨b,h,positive_output n n 0 b hn (by omega) rate,?_⟩
  simpa [multiplier,loss] using rate

#print axioms extract
end IndependentAudit.Full27
