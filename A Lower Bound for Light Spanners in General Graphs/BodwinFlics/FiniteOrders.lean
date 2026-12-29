import BodwinFlics.Main
/-! Corollary 5, finite orders. For each exceptional order n ≥ 2
use a tree. A singleton has zero MST weight and does not enter the
asymptotic lower bound. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners
attribute [local instance] Classical.propDecidable

theorem unit_tree (n : ℕ) (hn : 1 ≤ n) :
    ∃ X : Input n, UnitWeight X ∧ X.G.IsTree ∧
      (2 ≤ n → X.ratio X.G = 1) ∧
      ∀ (t : ℝ) H, IsSpanner X.G H X.w t → H = X.G := by
  let ne : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨_,_,_,T,_,hT⟩ := greedyOutput_preliminaries (completeGraph (Fin n))
    (fun _ => (1:ℝ)) 1 le_rfl (fun _ => zero_le_one) connected_top
  have hmin : IsMinimumSpanningTree T T (fun _ => (1:ℝ)) :=
    ⟨le_rfl,hT.2.1,fun S hS hs => hT.2.2 S (hS.trans hT.1) hs⟩
  let X : Input n := ⟨T,fun _ => 1,fun _ => zero_lt_one,T,hmin⟩
  have hu : UnitWeight X := fun _ => rfl
  have ht : X.G.IsTree := hT.2.1
  refine ⟨X,hu,ht,?_,?_⟩
  · intro hn'
    rw [unweighted_ratio X hu]
    have hcard := ht.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    have he : (X.G.edgeFinset.card : ℝ)+1 = n := by exact_mod_cast hcard
    have hge : (2:ℝ) ≤ n := by exact_mod_cast hn'
    rw [show (X.G.edgeFinset.card : ℝ) = (n:ℝ)-1 by linarith]
    exact div_self (by linarith)
  · intro t H hs
    exact theorem6_rigid X.nonneg (fun _ p hp => (ht.isAcyclic p hp).elim) hs

theorem corollary5_all_nontrivial_orders {k : ℕ} (hk : 2 ≤ k) (hg : GC (k-1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ X : Input n, ∀ H, IsSpanner X.G H X.w (2*(k:ℝ)-1) →
        (n:ℝ)^2 ≤ C * X.ratio H ^ (2*k-1) := by
  obtain ⟨C,hC,n₀,h⟩ := corollary5 hk hg
  refine ⟨max C ((n₀:ℝ)^2), hC.trans_le (le_max_left _ _),fun n hn => ?_⟩
  by_cases hsize : n₀ ≤ n
  · obtain ⟨X,hX⟩ := h n hsize
    exact ⟨X,fun H hs => (hX H hs).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg (X.ratio_nonneg H) _))⟩
  · obtain ⟨X,_,_,hX,hr⟩ := unit_tree n (by omega)
    refine ⟨X,fun H hs => ?_⟩
    rw [hr _ H hs,hX hn,one_pow,mul_one]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (Nat.cast_le.mpr (show n ≤ n₀ by omega)) 2).trans (le_max_right _ _)

/-- The even-girth comparison following Corollary 8, with the indicated
girth conjecture dependence. -/
theorem strict_gap_even {k : ℕ} (hk : 2 ≤ k) (hg : GC (k-1)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ X : Input n, Above X (2*(k:ℝ)) ∧
      ∀ Y : Input n, UnitWeight Y → Above Y (2*(k:ℝ)) → Y.ratio Y.G < X.ratio X.G :=
  strict_gap_of_girth hk (girth_construction hk hg)

end BodwinFlics
