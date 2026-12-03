import DirectedFlowCutGap.ExactEdgeFactorBoundaries
import DirectedFlowCutGap.LevelCut

/-! At total weight one, even a dense graph can require arbitrarily many
entries in an equal-weight list at the exact universal edge factor. -/
namespace DirectedFlowCutGap.UniformCutDenominator

open scoped NNReal BigOperators
variable {n : Nat}

private def first (n : Nat) : Fin (n+3) := ⟨0,by omega⟩
private def middle (n : Nat) : Fin (n+3) := ⟨1,by omega⟩
private def last (n : Nat) : Fin (n+3) := ⟨2,by omega⟩

def graph (n : Nat) : Digraph (Fin (n+3)) :=
  ⟨fun u v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v)⟩

private def extra (n : Nat) : Fin n ↪ Fin (n+3) :=
  ⟨fun v => ⟨v.val+3,by have := v.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg (fun v : Fin (n+3) => v.val) h))⟩

theorem dense (n : Nat) : n*n-n ≤ (graphEdges (graph n)).card := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag.map ((extra n).prodMap (extra n))
  have subset : pairs ⊆ graphEdges (graph n) := by
    intro e listed
    obtain ⟨⟨u,v⟩,distinct,rfl⟩ := Finset.mem_map.mp listed
    apply (mem_graphEdges _ _).mpr
    refine Or.inr (Or.inr ?_)
    exact ⟨Nat.le_add_left 3 u.val,Nat.le_add_left 3 v.val,
      fun eq => (Finset.mem_offDiag.mp distinct).2.2 ((extra n).injective eq)⟩
  simpa only [pairs,Finset.card_map,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card subset

private def left (n : Nat) : Fin (n+3) × Fin (n+3) := (first n,middle n)
private def right (n : Nat) : Fin (n+3) × Fin (n+3) := (middle n,last n)

noncomputable def weight (n q : Nat) (e : Fin (n+3) × Fin (n+3)) : ℝ≥0 :=
  if e = left n then (q : ℝ≥0)⁻¹ else if e = right n then 1-(q : ℝ≥0)⁻¹ else 0

private theorem left_ne_right : left n ≠ right n := by
  intro eq
  have values := congrArg (fun e : Fin (n+3) × Fin (n+3) => e.1.val) eq
  change 0 = 1 at values
  omega

private theorem left_mem : left n ∈ graphEdges (graph n) :=
  (mem_graphEdges _ _).mpr (Or.inl ⟨rfl,rfl⟩)

private theorem right_mem : right n ∈ graphEdges (graph n) :=
  (mem_graphEdges _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))

private theorem inverse_le_one {q : Nat} (positive : 0 < q) : (q : ℝ≥0)⁻¹ ≤ 1 := by
  have one : (1 : ℝ≥0) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  exact inv_le_one_of_one_le₀ one

theorem total_weight_one {q : Nat} (positive : 0 < q) :
    totalEdgeWeight (graph n) (weight n q) = 1 := by
  classical
  have subset : ({left n,right n} : Finset _) ⊆ graphEdges (graph n) := by
    exact Finset.insert_subset_iff.mpr ⟨left_mem,Finset.singleton_subset_iff.mpr right_mem⟩
  calc
    _ = ∑ e ∈ ({left n,right n} : Finset _), weight n q e := by
      symm
      apply Finset.sum_subset subset
      intro e _ absent
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at absent
      simp only [weight,absent.1,absent.2,ite_false]
    _ = 1 := by
      rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using (left_ne_right (n:=n))),
        Finset.sum_singleton]
      simp only [weight,left_ne_right.symm,ite_true,ite_false]
      exact add_tsub_cancel_of_le (inverse_le_one positive)

private theorem path_edges (p : SimplePath (graph n) (first n) (last n)) :
    left n ∈ p.edges ∧ right n ∈ p.edges := by
  obtain ⟨i,hi,_⟩ := p.exists_adjacent_break (fun v => v.val = 0) rfl (by change ¬ (2 : Nat) = 0; decide)
  obtain ⟨j,hj,hj'⟩ := p.exists_adjacent_break (fun v => v.val < 2) (by change (0 : Nat) < 2; decide)
    (by change ¬ (2 : Nat) < 2; decide)
  have a := p.adjacent i
  have b := p.adjacent j
  change (_ = 0 ∧ _ = 1) ∨ (_ = 1 ∧ _ = 2) ∨ (3 ≤ _ ∧ 3 ≤ _ ∧ _) at a b
  have stepI : p.edgeAt i = left n := by
    apply Prod.ext
    · exact Fin.ext hi
    · apply Fin.ext
      change (p.vertex i.succ).val = 1
      rcases a with ⟨_,h⟩ | ⟨x,_⟩ | ⟨x,_,_⟩ <;> omega
  have stepJ : p.edgeAt j = right n := by
    have next : (p.vertex j.castSucc).val = 1 ∧ (p.vertex j.succ).val = 2 := by
      rcases b with ⟨_,h⟩ | h | ⟨x,_,_⟩
      · omega
      · exact h
      · omega
    exact Prod.ext (Fin.ext next.1) (Fin.ext next.2)
  exact ⟨(p.mem_edges _).mpr ⟨i,stepI⟩,(p.mem_edges _).mpr ⟨j,stepJ⟩⟩

private def twoArcPath (n : Nat) : SimplePath (graph n) (first n) (last n) where
  edgeLength := 2
  vertex i := ⟨i.val,by have := i.isLt; omega⟩
  source_eq := rfl
  target_eq := rfl
  injective := fun _ _ h => Fin.ext (congrArg (fun v : Fin (n+3) => v.val) h)
  adjacent i := by
    fin_cases i
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

private theorem threshold {q : Nat} (positive : 0 < q) :
    (first n,last n) ∈ edgeThresholdDemands (graph n) (weight n q) := by
  apply (coe_le_edgeDistance_iff (graph n) (weight n q) _ _ 1).mpr
  intro p
  obtain ⟨a,b⟩ := path_edges p
  have together : ({left n,right n} : Finset _) ⊆ p.edges := by
    simp [Finset.insert_subset_iff,a,b]
  have atLeast := Finset.sum_le_sum_of_subset (f:=weight n q) together
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using (left_ne_right (n:=n))),
      Finset.sum_singleton] at atLeast
  simpa only [SimplePath.edgeWeight,weight,left_ne_right.symm,ite_true,ite_false,
    add_tsub_cancel_of_le (inverse_le_one positive)] using atLeast

private theorem hit (X : Finset (Fin (n+3) × Fin (n+3))) {q : Nat} (positive : 0 < q)
    (cuts : IsIntegralEdgeCut (graph n) X (edgeThresholdDemands (graph n) (weight n q))) :
    left n ∈ X ∨ right n ∈ X := by
  obtain ⟨e,onPath,inCut⟩ := cuts _ _ (threshold positive) (twoArcPath n)
  obtain ⟨i,rfl⟩ := (twoArcPath n).mem_edges e |>.mp onPath
  fin_cases i
  · exact Or.inl inCut
  · exact Or.inr inCut

theorem family_length {q : Nat} (positive : 0 < q)
    {L : List (Finset (Fin (n+3) × Fin (n+3)))} (nonempty : 0 < L.length)
    (cuts : ∀ X ∈ L, IsIntegralEdgeCut (graph n) X (edgeThresholdDemands (graph n) (weight n q)))
    (marginal : ∀ e ∈ graphEdges (graph n),
      (L.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤ (L.length : ℝ≥0) *
        ExactFlowCutGap.efg (n+3) (totalEdgeWeight (graph n) (weight n q)) * weight n q e) :
    q ≤ L.length := by
  classical
  let a := L.countP (fun X => decide (left n ∈ X))
  let b := L.countP (fun X => decide (right n ∈ X))
  have cover : L.length ≤ a+b := by
    have cover' (M : List (Finset (Fin (n+3) × Fin (n+3))))
        (each : ∀ X ∈ M, left n ∈ X ∨ right n ∈ X) :
        M.length ≤ M.countP (fun X => decide (left n ∈ X)) +
          M.countP (fun X => decide (right n ∈ X)) := by
      induction M with
      | nil => simp
      | cons X rest ih =>
        have tail := ih (fun Y listed => each Y (List.mem_cons_of_mem _ listed))
        rcases each X (List.mem_cons_self) with l | r
        · simp only [List.length_cons,List.countP_cons,l,decide_true,ite_true]
          split <;> omega
        · simp only [List.length_cons,List.countP_cons,r,decide_true,ite_true]
          split <;> omega
    exact cover' L (fun X listed => hit X positive (cuts X listed))
  have factor : ExactFlowCutGap.efg (n+3) (totalEdgeWeight (graph n) (weight n q)) = 1 := by
    rw [total_weight_one positive]
    exact ExactFlowCutGap.efg_one_budget_eq_one (by omega)
  have capA : (a : ℝ≥0) ≤ (L.length : ℝ≥0)*(q : ℝ≥0)⁻¹ := by
    simpa only [factor,Nat.cast_one,mul_one,weight,ite_true] using marginal (left n) left_mem
  have capB : (b : ℝ≥0) ≤ (L.length : ℝ≥0)*(1-(q : ℝ≥0)⁻¹) := by
    simpa only [factor,Nat.cast_one,mul_one,weight,left_ne_right.symm,ite_false,ite_true] using
      marginal (right n) right_mem
  have aPos : 0 < a := by
    by_contra! nonpos
    have zero : a = 0 := Nat.eq_zero_of_le_zero nonpos
    have lower : (L.length : ℝ≥0) ≤ b := by
      exact_mod_cast (show L.length ≤ b by omega)
    have complement : 1-(q : ℝ≥0)⁻¹ < 1 :=
      tsub_lt_self zero_lt_one (inv_pos.mpr (Nat.cast_pos.mpr positive))
    have strict := mul_lt_mul_of_pos_left complement (Nat.cast_pos.mpr nonempty : (0 : ℝ≥0) < L.length)
    rw [mul_one] at strict
    exact (not_lt_of_ge lower) (capB.trans_lt strict)
  have oneA : (1 : ℝ≥0) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have bound := (le_div_iff₀ (Nat.cast_pos.mpr positive : (0 : ℝ≥0) < q)).mp
    (by simpa only [div_eq_mul_inv] using oneA.trans capA)
  exact_mod_cast (show (q : ℝ≥0) ≤ L.length by simpa only [one_mul] using bound)

/-- Even with a complete directed subgraph on all but three vertices,
there is no finite bound on the exact uniform horizon depending only on
the number of vertices. The weights may have arbitrary denominators. -/
theorem no_vertex_bound (n bound : Nat) :
    ∃ w : Fin (n+3) × Fin (n+3) → ℝ≥0,
      totalEdgeWeight (graph n) w = 1 ∧
      ∀ L : List (Finset (Fin (n+3) × Fin (n+3))), 0 < L.length →
        (∀ X ∈ L, IsIntegralEdgeCut (graph n) X (edgeThresholdDemands (graph n) w)) →
        (∀ e ∈ graphEdges (graph n),
          (L.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤ (L.length : ℝ≥0) *
            ExactFlowCutGap.efg (n+3) (totalEdgeWeight (graph n) w) * w e) →
        bound < L.length := by
  refine ⟨weight n (bound+1),total_weight_one (by omega),?_⟩
  intro L nonempty cuts cap
  exact family_length (by omega) nonempty cuts cap

end DirectedFlowCutGap.UniformCutDenominator
