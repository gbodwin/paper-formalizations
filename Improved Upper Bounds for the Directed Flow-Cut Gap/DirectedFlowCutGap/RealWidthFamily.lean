import DirectedFlowCutGap.PriceWidthTransfer

/-! Uniform families at the unmodified total, for real weights. A local
width bound on the tiny arcs suffices, with no count of all actual arcs. -/
namespace DirectedFlowCutGap.RealWidthFamily
open scoped NNReal
open RealProtectedPrice (Good goal tiny)
open RealCutPriceLaw (Feasible)
open RealPriceHorizon (length sufficient)
open ForbiddenReach (keep)
open LocalReachWidth (Width)
open ExactFlowCutGap (efg efg_bound)
open WeakDecomposition (familyLaw familyLaw_support familyLaw_marginal)
variable {n : ℕ}

noncomputable section

def Horizon (n d : ℕ) := length (d*n) (n*n)

def Family (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (f : ℝ) (d : ℕ) :=
  ∃ X : Fin (Horizon n d) → Finset (Fin n × Fin n), (∀ i, Good G w (X i)) ∧
    ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(Horizon n d : ℝ) ≤ 8*f*(w e : ℝ)

theorem from_prices {G : Digraph (Fin n)} {w : Fin n × Fin n → ℝ≥0} {d : ℕ} {f : ℝ}
    (pos : 0 < n) (dp : 0 < d) (nonneg : 0 ≤ f)
    (price : Feasible (Good G w) (goal G w (2*f)) (d*n)) :
    Family G w f d := by
  have eq : Fintype.card (Fin n × Fin n) = n*n := by simp
  have size : 0 < Fintype.card (Fin n × Fin n) := eq.symm ▸ Nat.mul_pos pos pos
  have ready := sufficient (fun e => show 0 ≤ goal G w (2*f) e from
    mul_nonneg (by positivity) (actualEdgeWeight G w e).coe_nonneg) (Nat.mul_pos dp pos) size price
  rw [eq] at ready
  obtain ⟨X,valid,_,law⟩ := ready
  refine ⟨X,valid,fun e => (law e).trans ?_⟩
  have orig : (actualEdgeWeight G w e : ℝ) ≤ (w e : ℝ) := by
    unfold actualEdgeWeight
    split
    · exact le_rfl
    · exact (w e).coe_nonneg
  rw [goal,← mul_assoc,← mul_assoc]
  norm_num
  exact mul_le_mul_of_nonneg_left orig (by positivity)

theorem width {G : Digraph (Fin n)} {w : Fin n × Fin n → ℝ≥0} {d : ℕ} {f : ℝ}
    (pos : 0 < n) (two : 2 ≤ d) (oracle : HasEdgeRoundingFactor G w f)
    (thin : Width (keep G (tiny G w (2*f) (d*n))) d) :
    Family G w f d := by
  obtain ⟨C,sub,few,cover⟩ := PriceWidthTransfer.sparse thin two
  exact from_prices pos (by omega) oracle.nonneg
    (RealProtectedPrice.of_size oracle (Nat.mul_pos (by omega) pos) cover sub few)

def factor (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) : ℝ := efg n (totalEdgeWeight G w)

def light (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (d : ℕ) :=
  keep G (tiny G w (2*factor G w) (d*n))

theorem original (pos : 0 < n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {d : ℕ} (two : 2 ≤ d) (thin : Width (light G w d) d) :
    Family G w (factor G w) d :=
  width pos two (efg_bound n _ G w rfl) thin

theorem original_law (pos : 0 < n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    {d : ℕ} (two : 2 ≤ d) (thin : Width (light G w d) d) :
    ∃ X : Fin (Horizon n d) → Finset (Fin n × Fin n),
      let p := familyLaw (show 0 < Horizon n d from Nat.zero_lt_succ _) X
      (∀ Y ∈ p.support, Good G w Y) ∧
      ∀ e, (p.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*factor G w*(w e : ℝ) := by
  obtain ⟨X,ok,bound⟩ := original pos G w two thin
  refine ⟨X,fun _ member => familyLaw_support _ X _ ok member,fun e => ?_⟩
  rw [familyLaw_marginal]
  exact bound e

theorem symmetric (pos : 0 < n) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (sym : ∀ s t, G.Adj s t → G.Adj t s ∧ w (t,s) = w (s,t)) :
    Family G w (factor G w) 2 := by
  apply original pos G w le_rfl
  apply PriceWidthTransfer.returns
  intro s t arc
  obtain ⟨back,eq⟩ := sym s t arc.1
  have price : goal G w (2*factor G w) (t,s) = goal G w (2*factor G w) (s,t) := by
    rw [goal,goal,actualEdgeWeight_of_adj _ _ back,actualEdgeWeight_of_adj _ _ arc.1,eq]
  have mem : (t,s) ∈ tiny G w (2*factor G w) (2*n) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [price]
    exact (Finset.mem_filter.mp arc.2).2
  exact ⟨.cons ⟨back,mem⟩ (.refl _)⟩

end
end DirectedFlowCutGap.RealWidthFamily
