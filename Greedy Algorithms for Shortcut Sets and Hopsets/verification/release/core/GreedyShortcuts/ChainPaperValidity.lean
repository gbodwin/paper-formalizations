import GreedyShortcuts.ChainLevels
import GreedyShortcuts.ChainReferenceDistance

/-! Equivalence between the source-dependent edge filter and the paper's
path definition. The same characterization also identifies admissibility
in the fixed-reference correction with literal valid subsequences. -/
namespace GreedyShortcuts.ChainDistance.Context

open SimpleGraph DirectedPaths ChainFirst
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

structure PaperValid (H : Finset (V × V)) {s t : V} (p : DWalk s t) : Prop where
  available : Allowed (augment T.G (T.base ∪ H)) p
  simple : p.IsPath
  contiguous : ∀ (c : I) (i j k : ℕ), i ≤ j → j ≤ k → k ≤ p.length →
    label T.chains (p.getVert i) = some c → label T.chains (p.getVert k) = some c →
    label T.chains (p.getVert j) = some c
  entry : ∀ (c : I) (i : ℕ), i ≤ p.length → label T.chains (p.getVert i) = some c →
    (∀ j < i, label T.chains (p.getVert j) ≠ some c) →
    p.getVert i = ChainFirst.entry T.chains s c

theorem paperValid_iff_allowed {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (p : DWalk s t) : T.PaperValid H p ↔ Allowed (T.graph H s) p := by
  classical
  constructor
  · intro hp d hd
    refine ⟨hp.available d hd,?_⟩
    obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hd
    rw [← hget, Walk.darts_getElem_eq_getVert]
    change label T.chains (p.getVert i) = label T.chains (p.getVert (i+1)) ∨
      label T.chains (p.getVert (i+1)) = none ∨
      first T.chains s (p.getVert (i+1)) = p.getVert (i+1)
    by_cases hs : label T.chains (p.getVert i) = label T.chains (p.getVert (i+1))
    · exact Or.inl hs
    by_cases hn : label T.chains (p.getVert (i+1)) = none
    · exact Or.inr (Or.inl hn)
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hn
    have hi' : i+1 ≤ p.length := Nat.succ_le_of_lt (by simpa only [Walk.length_darts] using hi)
    have hbefore (j : ℕ) (hj : j < i+1) : label T.chains (p.getVert j) ≠ some c := by
      intro hjc
      exact hs ((hp.contiguous c j i (i+1) (Nat.le_of_lt_succ hj)
        (Nat.le_succ _) hi' hjc hc).trans hc.symm)
    exact Or.inr (Or.inr (by
      simpa only [first,hc] using (hp.entry c (i+1) hi' hc hbefore).symm))
  · intro hp
    refine ⟨allowed_mono (fun _ _ h => h.1) hp, allowed_isPath (T.graph_acyclic hH s) p hp, ?_, ?_⟩
    · intro c i j k hij hjk hk hi hc
      exact T.graph_convex hH hp hij hjk hk c hi hc
    · intro c i hi hc hbefore
      cases i with
      | zero =>
        simp only [Walk.getVert_zero] at hc ⊢
        simpa only [first,hc] using (T.first_self s).symm
      | succ i =>
        have hstep := allowed_vertex_step p hp i hi
        have hne : label T.chains (p.getVert i) ≠ label T.chains (p.getVert (i+1)) :=
          fun he => hbefore i (Nat.lt_succ_self _) (he.trans hc)
        have hnone : label T.chains (p.getVert (i+1)) ≠ none := by simp [hc]
        have hfirst := (hstep.2.resolve_left hne).resolve_left hnone
        simpa only [first,hc] using hfirst.symm

theorem distance_paper_minimum {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (h : Reachable T.G s t) :
    (∃ p : DWalk s t, T.PaperValid H p ∧ T.count p = T.distance H s t) ∧
      ∀ p : DWalk s t, T.PaperValid H p → T.distance H s t ≤ T.count p := by
  obtain ⟨p,hp,he⟩ := T.distance_spec H h
  exact ⟨⟨p,(T.paperValid_iff_allowed hH p).mpr hp,he⟩,
    fun q hq => T.distance_le_walk H h q ((T.paperValid_iff_allowed hH q).mp hq)⟩

end GreedyShortcuts.ChainDistance.Context

namespace GreedyShortcuts.ChainFixedReference

open DirectedPaths
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I) (P : Priorities T)

theorem admissible_iff_paper_subsequence {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (p : DWalk s t) :
    Admissible T P H p ↔ T.PaperValid H p ∧
      ∃ hr : Reachable T.G s t, p.support.Sublist (reference T P s t hr).support := by
  rw [admissible_iff_sublist T P hH, T.paperValid_iff_allowed hH p]

end GreedyShortcuts.ChainFixedReference
