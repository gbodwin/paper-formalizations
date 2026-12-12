import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.RationalUpperFactorCertificate

/-! Check a branching lower-factor proof using monotone pruning of cuts. -/
namespace DirectedFlowCutGap.EdgeFactorRefutation

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalExactEdgeOracle (arcSet arcSet_value checkDemandCut)
open CompactExactCutLaw (Edge rationalWeight rationalWeight_eq)

inductive Proof (n : ℕ)
  | expensive
  | impossible
  | split (arc : Edge n) (included excluded : Proof n)

def cost {n : ℕ} (p : Edge n → ℚ) (C : Finset (Edge n)) : ℚ := ∑ e ∈ C, p e

def budget {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) (p : Edge n → ℚ) : ℚ :=
  k * ∑ e ∈ arcSet A, p e * rationalWeight w e

def checkBranch {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (p : Edge n → ℚ) (limit : ℚ) :
    Finset (Edge n) → Finset (Edge n) → Proof n → Bool
  | required, _, .expensive => decide (limit < cost p required)
  | _, allowed, .impossible => !(checkDemandCut A D allowed)
  | required, allowed, .split arc included excluded =>
    decide (arc ∈ allowed ∧ arc ∉ required) &&
      checkBranch A D p limit (insert arc required) allowed included &&
      checkBranch A D p limit required (allowed.erase arc) excluded

def check {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) (p : Edge n → ℚ) (tree : Proof n) : Bool :=
  decide (∀ e, 0 ≤ p e) && checkBranch A (demands A w) p (budget A w k p) ∅ (arcSet A) tree

private theorem branch_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (p : Edge n → ℚ)
    (nonneg : ∀ e, 0 ≤ p e) (limit : ℚ) (tree : Proof n)
    (required allowed C : Finset (Edge n))
    (checked : checkBranch A (demands A w) p limit required allowed tree = true)
    (required_in : required ⊆ C) (within : C ⊆ allowed) (onGraph : allowed ⊆ graphEdges (graph A))
    (cuts : IsIntegralEdgeCut (graph A) C (edgeThresholdDemands (graph A) (weights w))) :
    limit < cost p C := by
  induction tree generalizing required allowed with
  | expensive =>
    exact (of_decide_eq_true checked).trans_le (Finset.sum_le_sum_of_subset_of_nonneg required_in (fun e _ _ => nonneg e))
  | impossible =>
    have enough : checkDemandCut A (demands A w) allowed = true := by
      apply (RationalExactEdgeOracle.checkDemandCut_original_iff A w allowed).mpr
      exact ⟨onGraph, fun s t h => edgeCutsPair_mono within
        (cuts s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp h))⟩
    simp [checkBranch,enough] at checked
  | split e withArc withoutArc withIH withoutIH =>
    simp only [checkBranch,Bool.and_eq_true] at checked
    by_cases belongs : e ∈ C
    · exact withIH (insert e required) allowed checked.1.2
        (Finset.insert_subset_iff.mpr ⟨belongs,required_in⟩) within onGraph
    · have after : C ⊆ allowed.erase e := fun other h =>
        Finset.mem_erase.mpr ⟨fun eq => belongs (eq ▸ h),within h⟩
      exact withoutIH required (allowed.erase e) checked.2 required_in after
        ((Finset.erase_subset _ _).trans onGraph)

theorem check_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (p : Edge n → ℚ) (tree : Proof n) (checked : check A w k p tree = true) :
    ¬ HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨nonneg,proof⟩ := checked
  intro factor
  let c (e : Edge n) : ℝ≥0 := ⟨(p e : ℝ),by exact_mod_cast nonneg e⟩
  have cval (e : Edge n) : (c e : ℝ) = (p e : ℝ) := rfl
  obtain ⟨C,actual,valid,affordable⟩ := factor.round c
  have original : C ⊆ arcSet A := (arcSet_value A).symm ▸ actual
  have high := branch_sound A w p nonneg _ tree ∅ (arcSet A) C proof (Finset.empty_subset _) original
    (le_of_eq (arcSet_value A)) valid
  have priced : ((budget A w k p : ℚ) : ℝ) < (cost p C : ℝ) := by exact_mod_cast high
  have cost_eq : (edgeCutCost (graph A) c C : ℝ) = (cost p C : ℝ) := by
    rw [edgeCutCost_eq_sum_of_subset _ _ actual,NNReal.coe_sum]
    simp only [cost,Rat.cast_sum,cval]
  have budget_eq : (k : ℝ)*(weightedEdgeCost (graph A) c (weights w) : ℝ) =
      (budget A w k p : ℝ) := by
    simp only [budget,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum,arcSet_value,weightedEdgeCost,
      NNReal.coe_sum,NNReal.coe_mul,rationalWeight_eq,cval]
  rw [cost_eq,budget_eq] at affordable
  exact (not_lt_of_ge affordable) priced

private theorem split_insert_sdiff {n : ℕ} (required allowed : Finset (Edge n)) (e : Edge n) :
    allowed \ insert e required = (allowed \ required).erase e := by
  ext other
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
  tauto

private theorem split_erase_sdiff {n : ℕ} (required allowed : Finset (Edge n)) (e : Edge n) :
    allowed.erase e \ required = (allowed \ required).erase e := by
  ext other
  simp only [Finset.mem_sdiff,Finset.mem_erase]
  tauto

def Proof.depth {n : ℕ} : Proof n → ℕ
  | .expensive | .impossible => 0
  | .split _ included excluded => max included.depth excluded.depth + 1

private theorem branch_depth {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (p : Edge n → ℚ) (limit : ℚ) (tree : Proof n) (required allowed : Finset (Edge n))
    (checked : checkBranch A D p limit required allowed tree = true) :
    tree.depth ≤ (allowed \ required).card := by
  induction tree generalizing required allowed with
  | expensive => exact Nat.zero_le _
  | impossible => exact Nat.zero_le _
  | split e _ _ withIH withoutIH =>
    simp only [checkBranch,Bool.and_eq_true,decide_eq_true_eq] at checked
    have member : e ∈ allowed \ required := Finset.mem_sdiff.mpr checked.1.1
    have yes := withIH (insert e required) allowed checked.1.2
    have no := withoutIH required (allowed.erase e) checked.2
    rw [split_insert_sdiff] at yes
    rw [split_erase_sdiff] at no
    exact Nat.succ_le_of_lt ((max_le yes no).trans_lt (Finset.card_erase_lt_of_mem member))

theorem check_depth {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (p : Edge n → ℚ) (tree : Proof n) (checked : check A w k p tree = true) :
    tree.depth ≤ (arcSet A).card := by
  simp only [check,Bool.and_eq_true] at checked
  have branch := checked.2
  simpa only [Finset.sdiff_empty] using branch_depth A (demands A w) p _ tree ∅ (arcSet A) branch

private theorem exists_branch {n : ℕ} (A : Adjacency n) (w : Weights n)
    (p : Edge n → ℚ) (limit : ℚ)
    (priced : ∀ C ⊆ arcSet A, checkDemandCut A (demands A w) C = true → limit < cost p C)
    (required allowed : Finset (Edge n)) (nested : required ⊆ allowed) (actual : allowed ⊆ arcSet A) :
    ∃ tree, checkBranch A (demands A w) p limit required allowed tree = true := by
  generalize sizeEq : (allowed \ required).card = size
  induction size using Nat.strong_induction_on generalizing required allowed with
  | h size ih =>
    by_cases valid : checkDemandCut A (demands A w) allowed = true
    · by_cases high : limit < cost p required
      · exact ⟨.expensive, by simp [checkBranch,high]⟩
      · have proper : required ⊂ allowed := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨nested,?_⟩
          intro same
          exact high (same ▸ priced allowed actual valid)
        obtain ⟨e, good, new⟩ := Finset.exists_of_ssubset proper
        have member : e ∈ allowed \ required := Finset.mem_sdiff.mpr ⟨good,new⟩
        have smaller : ((allowed \ required).erase e).card < size := by
          rw [← sizeEq]
          exact Finset.card_erase_lt_of_mem member
        have subInsert : insert e required ⊆ allowed := Finset.insert_subset_iff.mpr ⟨good,nested⟩
        have subErase : required ⊆ allowed.erase e := fun other inside =>
          Finset.mem_erase.mpr ⟨fun eq => new (eq ▸ inside),nested inside⟩
        obtain ⟨yes,passYes⟩ := ih _ (by rwa [split_insert_sdiff]) _ _ subInsert actual rfl
        obtain ⟨no,passNo⟩ := ih _ (by rwa [split_erase_sdiff]) _ _ subErase
          ((Finset.erase_subset _ _).trans actual) rfl
        exact ⟨.split e yes no, by simp [checkBranch,good,new,passYes,passNo]⟩
    · exact ⟨.impossible, by simp [checkBranch,valid]⟩

theorem exists_refutation {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (fails : ¬ HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ)) :
    ∃ p tree, check A w k p tree = true := by
  cases price : RationalInstanceEdgeFactor.counterprice A w k with
  | none => exact (fails ((RationalInstanceEdgeFactor.counterprice_none_iff A w k).mp price)).elim
  | some x =>
    obtain ⟨nonneg, gaps⟩ := RationalInstanceEdgeFactor.counterprice_spec A w k x price
    let p (e : Edge n) := x (finProdFinEquiv e)
    let c (e : Edge n) : ℝ≥0 := ⟨(p e : ℝ),nonneg _⟩
    have hnonneg (e : Edge n) : 0 ≤ p e := by exact_mod_cast nonneg (finProdFinEquiv e)
    have costField (e : Edge n) : (c e : ℝ) = (p e : ℝ) := rfl
    have objective : (budget A w k p : ℝ) = (k : ℝ)*
        mwPotential (fun e => (actualEdgeWeight (graph A) (weights w) e : ℝ)) (fun e => (p e : ℝ)) := by
      have masked : (weightedEdgeCost (graph A) c (weights w) : ℝ) =
          mwPotential (fun e => (actualEdgeWeight (graph A) (weights w) e : ℝ)) (fun e => (p e : ℝ)) := by
        rw [coe_weightedEdgeCost_eq_mwPotential]
        simp only [costField]
      rw [← masked]
      simp only [budget,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum,arcSet_value,weightedEdgeCost,
        NNReal.coe_sum,NNReal.coe_mul,rationalWeight_eq,costField]
    have priced (C : Finset (Edge n)) (actual : C ⊆ arcSet A)
        (valid : checkDemandCut A (demands A w) C = true) : budget A w k p < cost p C := by
      have good := (RationalExactEdgeOracle.checkDemandCut_original_iff A w C).mp valid
      have listed : C ∈ RationalExactEdgeOracle.candidates A (demands A w) ∅ := by
        apply (RationalExactEdgeOracle.mem_candidates A (demands A w) C ∅).mpr
        exact ⟨(arcSet_value A) ▸ actual,good.2,Finset.disjoint_empty_right _⟩
      have step := gaps C listed
      change (1 : ℝ) ≤ (∑ e ∈ C, (p e : ℝ)) -
        (k : ℝ) * mwPotential (fun e => (actualEdgeWeight (graph A) (weights w) e : ℝ))
          (fun e => (p e : ℝ)) at step
      have cutCost : (cost p C : ℝ) = ∑ e ∈ C, (p e : ℝ) := Rat.cast_sum ..
      rw [← objective,← cutCost] at step
      exact_mod_cast (show (budget A w k p : ℝ) < (cost p C : ℝ) by linarith only [step])
    obtain ⟨tree,pass⟩ := exists_branch A w p _ priced ∅ (arcSet A) (Finset.empty_subset _) (fun _ h => h)
    exact ⟨p,tree,by simp [check,hnonneg,pass]⟩

def checkLeast {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (p : Edge n → ℚ) (tree : Proof n) : Bool :=
  RationalUpperFactorCertificate.check A w k cut mass &&
    (if k = 0 then true else check A w (k-1) p tree)

theorem checkLeast_sound {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (p : Edge n → ℚ) (tree : Proof n)
    (accepted : checkLeast A w k cut mass p tree = true) :
    RationalInstanceEdgeFactor.least A w = k := by
  simp only [checkLeast,Bool.and_eq_true] at accepted
  have upper := RationalUpperFactorCertificate.check_sound _ _ _ _ _ accepted.1
  have atMost := RationalInstanceEdgeFactor.least_le_of_factor A w k upper
  by_cases zero : k = 0
  · omega
  · have below := check_sound A w (k-1) p tree (by simpa [zero] using accepted.2)
    apply Nat.le_antisymm atMost
    by_contra! smaller
    apply below
    have earlier : (RationalInstanceEdgeFactor.least A w : ℝ) ≤ (↑(k-1) : ℝ) := by
      exact_mod_cast (show RationalInstanceEdgeFactor.least A w ≤ k-1 by omega)
    have valid := RationalInstanceEdgeFactor.least_valid A w
    refine ⟨Nat.cast_nonneg _, fun price => ?_⟩
    obtain ⟨C,onGraph,good,within⟩ := valid.round price
    exact ⟨C,onGraph,good,within.trans (mul_le_mul_of_nonneg_right earlier (by positivity))⟩

theorem exists_least_certificate {n : ℕ} (A : Adjacency n) (w : Weights n) :
    ∃ s ≤ (arcSet A).card+1, ∃ (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ) (p : Edge n → ℚ) (tree : Proof n),
      checkLeast A w (RationalInstanceEdgeFactor.least A w) cut mass p tree = true := by
  let k := RationalInstanceEdgeFactor.least A w
  obtain ⟨s,bound,cut,mass,accepted⟩ := RationalUpperFactorCertificate.exists_sparse_certificate
    A w k (RationalInstanceEdgeFactor.least_valid A w)
  refine ⟨s,by simpa only [arcSet_value] using bound,cut,mass,?_⟩
  by_cases zero : k = 0
  · refine ⟨fun _ => 0,.impossible,?_⟩
    change checkLeast A w k cut mass (fun _ => 0) .impossible = true
    unfold checkLeast
    rw [accepted]
    simp [zero]
  · have fails : ¬ HasEdgeRoundingFactor (graph A) (weights w) ((k-1 : ℕ) : ℝ) := by
      intro valid
      have le := RationalInstanceEdgeFactor.least_le_of_factor A w (k-1) valid
      change k ≤ k-1 at le
      omega
    obtain ⟨p,tree,pass⟩ := exists_refutation A w (k-1) fails
    refine ⟨p,tree,?_⟩
    change checkLeast A w k cut mass p tree = true
    simp [checkLeast,accepted,zero,pass]

end DirectedFlowCutGap.EdgeFactorRefutation
