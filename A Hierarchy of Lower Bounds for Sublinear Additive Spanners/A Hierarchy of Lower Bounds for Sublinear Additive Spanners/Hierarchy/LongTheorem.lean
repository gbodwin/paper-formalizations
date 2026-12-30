import Hierarchy.LongDistance
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Peel Promote Filter Topology
noncomputable section
variable {V : Type} [Fintype V] {K R : ℕ}

/-- For each fixed K and R, both limiting coefficients equal 4K at
the original repaired radius and size. No uniformity in R is assumed. -/
theorem fixed_3_6 (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Tendsto (coefficient K) atTop (𝓝 (4*(K:ℝ))) ∧
    Tendsto (FullBlock.rate K R) atTop (𝓝 (4*(K:ℝ))) ∧
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      (2*(K:ℝ)+10)*sizeTerm (Fintype.card V) K R ∧ LongGuarantee G S K R := by
  obtain ⟨D,c,⟨T⟩⟩ := construct (input G) hn (by omega : 1 ≤ K) R
  exact ⟨Peel.limit hk,FullBlock.fixed_limit K R,_,(Nat.cast_le.mpr ((edges _ _).trans c)).trans (size_coarse hn K R),T.longGuarantee hk hr⟩

/-- The same strengthening for each individual history. -/
theorem fixed_3_6_sampled (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : History V → SimpleGraph V, (∀ s, LongGuarantee G (S s) K R) ∧
      chain (Promote.schedule (Fintype.card V) K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (K+2:ℝ)*Fintype.card V + (K+6:ℝ)*sizeTerm (Fintype.card V) K R := by
  choose D cost fit using fun s => Promote.assemble (input G) s hk R
  refine ⟨fun s => (subgraph (input G) (D s)).simple,fun s => (fit s).some.longGuarantee hk hr,?_⟩
  apply le_trans _ (expected_bill (input G) hn hk R)
  apply Promote.compare _ (rate_ok hn (by unfold sizeTerm; positivity) R)
  intro s
  exact Nat.cast_le.mpr ((edges _ _).trans (cost s))

end
end Hierarchy.Upper
