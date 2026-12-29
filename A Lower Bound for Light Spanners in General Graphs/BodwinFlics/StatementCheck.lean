import BodwinFlics.FiniteOrders
/-! Independent signatures for the headline claims, using the paper's
distance test, explicit extremal function and actual MST ratio. No aliases
for GC, Scale, LowerFamily, FixedStretch or IsSpanner in the signatures. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners
open scoped ENNReal

theorem theorem4_distance (k : ℕ) (hk : 2 ≤ k)
    (h : ∃ D : ℝ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (m:ℝ)^k ≤ D * (extremalEdges m (2*(k-1)):ℝ)^(k-1)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (ε : ℝ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ),
        (∀ e, 0 < w e) ∧ G.Connected ∧ 0 < ε ∧ ε < 1/2 ∧
        1 ≤ A * (ε^(2*k-1) * n) ∧ ε^(2*k-1) * n ≤ A ∧
        ∀ T, IsMinimumSpanningTree G T w →
        ∀ H : SimpleGraph (Fin n), H ≤ G →
        (∀ u v, weightedDistance H w u v ≤
          ENNReal.ofReal ((1+ε)*(2*(k:ℝ)-1)) * weightedDistance G w u v) →
        (n:ℝ) ≤ B * ε * (totalWeight H w / totalWeight T w)^k := by
  have hc : GC (k-1) := by
    unfold GC gamma
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact h
  obtain ⟨A,B,hA,hB,n₀,hfam⟩ := theorem4 hk hc
  refine ⟨A,B,hA,hB,n₀,fun n hn => ?_⟩
  obtain ⟨ε,X,⟨he,hhalf,hlo,hhi⟩,hsp⟩ := hfam n hn
  have hc' : X.G.Connected := X.mst.2.1.connected.mono X.mst.1
  refine ⟨ε,X.G,X.w,X.positive,hc',he,hhalf,hlo,hhi,fun T ht H hle hdist => ?_⟩
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < stretch k ε := mul_pos (by linarith) (by linarith)
  have hl := hsp H ((isSpanner_iff_distance _ _ _ X.nonneg _ hs).mpr ⟨hle,hdist⟩)
  rw [X.ratio_eq H T ht] at hl
  exact hl

theorem corollary5_distance (k : ℕ) (hk : 2 ≤ k)
    (h : ∃ D : ℝ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (m:ℝ)^k ≤ D * (extremalEdges m (2*(k-1)):ℝ)^(k-1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ),
        (∀ e, 0 < w e) ∧ G.Connected ∧
        ∀ T, IsMinimumSpanningTree G T w →
        ∀ H : SimpleGraph (Fin n), H ≤ G →
        (∀ u v, weightedDistance H w u v ≤
          ENNReal.ofReal (2*(k:ℝ)-1) * weightedDistance G w u v) →
        (n:ℝ)^2 ≤ A * (totalWeight H w / totalWeight T w)^(2*k-1) := by
  have hc : GC (k-1) := by
    unfold GC gamma
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact h
  obtain ⟨A,hA,hfam⟩ := corollary5_all_nontrivial_orders hk hc
  refine ⟨A,hA,fun n hn => ?_⟩
  obtain ⟨X,hsp⟩ := hfam n hn
  have hc' : X.G.Connected := X.mst.2.1.connected.mono X.mst.1
  refine ⟨X.G,X.w,X.positive,hc',fun T ht H hle hdist => ?_⟩
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < 2*(k:ℝ)-1 := by linarith
  have hl := hsp H ((isSpanner_iff_distance _ _ _ X.nonneg _ hs).mpr ⟨hle,hdist⟩)
  rw [X.ratio_eq H T ht] at hl
  exact hl

end BodwinFlics
