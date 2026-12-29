import LightSpanners.Construction
import LightSpanners.Weight
import Mathlib.Tactic.Positivity

/-!
Bodwin–Flics, arXiv:2406.04459v3, §§1–1.1.
IsSpanner is equivalent to the all-pairs distance inequality by
LightSpanners.isSpanner_iff_distance. Positive edge weights are used whenever
we divide by the largest weight of a cycle.
-/

namespace BodwinFlics
open SimpleGraph LightSpanners
variable {V : Type*} {G H : SimpleGraph V} {w : Sym2 V → ℝ} {t g : ℝ}

theorem spanner_mono (hw : ∀ e, 0 ≤ w e) (h : IsSpanner G H w t) (ht : t ≤ g) :
    IsSpanner G H w g := by
  refine ⟨h.1, fun x y p => ?_⟩
  obtain ⟨q,hq⟩ := h.2 x y p
  exact ⟨q, hq.trans (mul_le_mul_of_nonneg_right ht (walkWeight_nonneg w hw p))⟩

/-- Theorem 6, existence. No connectedness hypothesis is needed. -/
theorem theorem6_exists [Fintype V] (G : SimpleGraph V) (hw : ∀ e, 0 ≤ w e) (ht : 1 ≤ t) :
    ∃ H, IsSpanner G H w t ∧ WeightedGirthAbove H w (t+1) := by
  classical
  refine ⟨greedyOutput G w t, ?_, ?_⟩
  · simpa only [greedyInput_graph, greedyOutput] using
      greedy_isSpanner w t ht hw (greedyInput G w) (greedyInput_nondiag G w)
  · exact greedy_weightedGirth w t (by linarith) (greedyInput G w) (greedyInput_sorted G w)

/-- Theorem 6, necessity. A missing edge and a shortest replacement path
give a simple cycle contradicting the strict weighted-girth threshold. -/
theorem theorem6_rigid [Fintype V] (hw : ∀ e, 0 ≤ w e)
    (hg : WeightedGirthAbove G w (t+1)) (hs : IsSpanner G H w t) : H = G := by
  classical
  apply le_antisymm hs.1
  intro u v huv
  by_contra hmiss
  obtain ⟨q, hq⟩ := hs.2 v u huv.symm.toWalk
  obtain ⟨r, hr, hmin⟩ := exists_minimum_walk H w hw v u ⟨q⟩
  have hshort := (hmin q).trans hq
  simp only [Adj.toWalk, walkWeight_cons, walkWeight_nil, add_zero,
    show s(v,u) = s(u,v) from Sym2.eq_swap] at hshort
  have hn : s(u,v) ∉ (r.mapLe hs.1).edges := by
    intro hm
    apply hmiss
    exact (mem_edgeSet H).mp (r.edges_subset_edgeSet (by simpa using hm))
  have hc := (Walk.cons_isCycle_iff (r.mapLe hs.1) huv).mpr ⟨hr.mapLe hs.1, hn⟩
  have hbad := hg u _ hc s(u,v) (by simp)
  simp only [walkWeight_cons, walkWeight_mapLe] at hbad
  linarith

/-- The exact threshold in the construction exceeds the spanner threshold
by ε. This distinction is also needed when comparing with unweighted graphs. -/
theorem construction_rigid [Fintype V] (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ e, 0 ≤ w e) (hg : WeightedGirthAbove G w ((1+ε)*(2*(k:ℝ))))
    (hs : IsSpanner G H w ((1+ε)*(2*(k:ℝ)-1))) : H = G := by
  apply theorem6_rigid hw _ hs
  intro a p hp e he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : (1+ε)*(2*(k:ℝ)-1)+1 ≤
    (1+ε)*(2*(k:ℝ))) (hw e)) (hg a p hp e he)

theorem unit_walk (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    walkWeight (fun _ => 1) p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_comm]

theorem unit_cycle {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    normalizedCycleWeight (fun _ => 1) p hp = (p.length : ℝ) := by
  simp [normalizedCycleWeight, cycleMaxWeight, unit_walk]

theorem sum_le_length_mul {u v : V} (p : G.Walk u v) {M : ℝ}
    (h : ∀ e ∈ p.edges, w e ≤ M) : walkWeight w p ≤ p.length * M := by
  induction p with
  | nil => simp
  | @cons x y z a p ih =>
    have hx := h s(x,y) (by simp)
    have hy := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [walkWeight_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem length_gt_of_weightedGirth (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (hg : WeightedGirthAbove G w g) {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    g < (p.length : ℝ) := by
  obtain ⟨⟨e,he,hmax⟩, hub⟩ := cycleMaxWeight_spec w p hp
  have h := hg a p hp e he
  rw [← hmax] at h
  exact (mul_lt_mul_iff_left₀ (cycleMaxWeight_pos hw p hp)).mp
    (h.trans_le (sum_le_length_mul p hub))

end BodwinFlics
