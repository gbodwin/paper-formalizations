import Hierarchy.TwoRegimes
import Hierarchy.RandomSpanner
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Peel Promote Filter Topology
noncomputable section
variable {V : Type} [Fintype V] {K R : ℕ}

/-- Sharpen the actual distances of the original deterministic construction,
without changing its radius, samples, path purchases or edge budget. -/
theorem sharp_original (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      (2*(K:ℝ)+10)*sizeTerm (Fintype.card V) K R ∧ Sharp G S K R := by
  obtain ⟨D,c,⟨T⟩⟩ := construct (input G) hn (by omega : 1 ≤ K) R
  exact ⟨_,(Nat.cast_le.mpr ((edges _ _).trans c)).trans (size_coarse hn K R),T.sharp hk hr⟩

/-- The same strengthening for each individual history. -/
theorem sharp_sampled (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : History V → SimpleGraph V, (∀ s, Sharp G (S s) K R) ∧
      chain (Promote.schedule (Fintype.card V) K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (K+2:ℝ)*Fintype.card V + (K+6:ℝ)*sizeTerm (Fintype.card V) K R := by
  choose D cost fit using fun s => Promote.assemble (input G) s hk R
  refine ⟨fun s => (subgraph (input G) (D s)).simple,fun s => (fit s).some.sharp hk hr,?_⟩
  apply le_trans _ (expected_bill (input G) hn hk R)
  apply Promote.compare _ (rate_ok hn (by unfold sizeTerm; positivity) R)
  intro s
  exact Nat.cast_le.mpr ((edges _ _).trans (cost s))

/-- One graph with both distance regimes and the other simultaneous profile
guarantees. The construction radius is 2R+6, the transition distance is R^K. -/
theorem sharp_3_6 (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Tendsto (coefficient K) atTop (𝓝 (4*(K:ℝ))) ∧
    ∃ S : SimpleGraph V, (S.edgeFinset.card:ℝ) ≤
      3*(2*(K:ℝ)+10)*sizeTerm (Fintype.card V) K R ∧
      Sharp G S K (radius R) ∧ Preserves G S (sharpTarget K R) := by
  obtain ⟨S,c,h⟩ := sharp_original G hn hk (show 4 ≤ radius R by unfold radius;omega)
  refine ⟨Peel.limit hk,S,c.trans ?_,h,h.extended hk hr⟩
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (radius_size hk _ _) (by positivity)

theorem sharp_3_6_sampled (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : History V → SimpleGraph V,
      (∀ s, Sharp G (S s) K (radius R) ∧ Preserves G (S s) (sharpTarget K R)) ∧
      chain (Promote.schedule (Fintype.card V) K (radius R)) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (K+2:ℝ)*Fintype.card V + (K+6:ℝ)*(3*sizeTerm (Fintype.card V) K R) := by
  obtain ⟨S,h,c⟩ := sharp_sampled G hn hk (show 4 ≤ radius R by unfold radius;omega)
  exact ⟨S,fun s => ⟨h s,(h s).extended hk hr⟩,c.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (radius_size hk _ _) (by positivity)) _)⟩
end
end Hierarchy.Upper
