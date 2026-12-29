import Spanning.GuardDecode

/-! PDF p. 14. The precise distributional implication. A sufficient
hypothesis is a 2/3 bound on success of a single local decoder on one
block. No joint hardness or counterfactual transcript law is assumed. -/
namespace Spanning.Lower.Guard
open Finset Exposure
variable {n b N p q k s d a : ℕ}

theorem excess_sound (L : Fin b × Vertex n ≃ Vertex N) (x : Boards n b)
    (P : Scheme N p q) {i : P.Seed} (m : i ∈ excess L x P k s) :
    ∃ H, Spans (copies L x).graph H ∧ H.card ≤ k ∧
      s < (H.filter fun e => (L.symm e.1).1 ∉ touched L x (P.program i)).card ∧
      ∀ v w, respond (copies L x) (P.program i) v w = true ↔ key v w ∈ H := by
  classical
  obtain ⟨w,e⟩ := mem_filter.mp m
  obtain ⟨_,H,sp,size,ans⟩ := mem_filter.mp w
  refine ⟨H,sp,size,e.trans_le (card_le_card ?_),fun v w => ans v w (by simp)⟩
  intro t ht
  exact mem_filter.mpr ⟨quiet_sub L x _ ans ht,(mem_filter.mp ht).2.1⟩

/-- A single output, jointly successful with strictly more than s
distinct edges inside untouched blocks, occurs with probability >1/96.
The one-block law is a uniform tagged family, allowing multiplicities. -/
theorem simultaneous (L : Fin b × Vertex n ≃ Vertex N)
    {J : Type} (U : Finset J) (showI : J → Input n) (live : U.Nonempty)
    (regular : ∀ I ∈ U, ∀ v, (showI I).degree v = d)
    (bp : 0 < b) (np : 0 < n) (dp : 0 < d) (ap : 0 < a)
    (P : Scheme N p q)
    (ok : ∀ x ∈ boards U b, 2*P.coins.card ≤ 3*(wins P (copies L (showI ∘ x)) k false).card)
    (budget : 32*(p*(n*d)+a*5*(2*s+p*(n*d))) ≤ b*(n*d))
    (hard : ∀ Q : ReaderTree n (probes q a + probes q a),
      U.card ≤ 3*(∑ I ∈ U, errorBit (success a d (showI I) Q))) :
    (boards U b).card*P.coins.card < 96*(∑ x ∈ boards U b, (excess L (showI ∘ x) P k s).card) := by
  by_contra! h
  obtain ⟨Q,t⟩ := localized L U showI live regular bp np dp ap P ok h budget
  have m : (∑ I ∈ U, errorBit (success a d (showI I) (symmetric Q))) ≤
      ∑ I ∈ U, errorBit (lcaGood d a (showI I) Q) := by
    apply sum_le_sum
    intro I hi
    simpa only [mistakes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] using as_lca a _ (regular I hi) [Q]
  have z := hard (symmetric Q)
  have l := card_pos.mpr live
  change 4*(∑ I ∈ U, errorBit (lcaGood d a (showI I) Q)) ≤ U.card at t
  omega

end Spanning.Lower.Guard
