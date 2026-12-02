import DirectedFlowCutGap.RefinedSurplusBlocks
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire
import DirectedFlowCutGap.BinaryFamilyMap

/-! Check a supplied vertex labeling against adjacency and a
local budget check. Consistency certifies path coverage and disjoint
ownership without an original-demand or exact-factor search. -/
namespace DirectedFlowCutGap.LabelledSurplusDraw

open scoped NNReal ENNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RefinedSurplusBlocks (restrict)
open SurplusExcessWire (Accepted)
open WeakDecomposition (familyLaw familyLaw_marginal)

def block {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (i : Fin k) : Finset (Edge n) :=
  (arcSet A).filter fun e => label e.1 = i

def check {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) : Bool :=
  ((RetainedTapeInput.allPairs n).all fun e =>
    !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) &&
  ((List.finRange k).all fun i =>
    let B := restrict A (block A label i)
    decide (originalTotal B w < 1 ∨ Accepted B w))

private theorem compatible {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) :
    ∀ ⦃s t⦄, (graph A).Adj s t → label s = label t := by
  intro s t edge
  unfold check at verified
  simp only [Bool.and_eq_true] at verified
  have observed := List.all_eq_true.mp verified.1 (s,t) (by simp)
  have actual : A[s.val][t.val] = true := edge
  simpa only [actual, Bool.not_true, Bool.false_or, decide_eq_true_eq] using observed

private theorem budget_spec {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) (i : Fin k) :
    let B := restrict A (block A label i)
    originalTotal B w < 1 ∨ Accepted B w := by
  unfold check at verified
  simp only [Bool.and_eq_true] at verified
  exact of_decide_eq_true (List.all_eq_true.mp verified.2 i (List.mem_finRange i))

def build {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    Fin (2*n) → Finset (Edge n) :=
  RefinedSurplusBlocks.build A w (block A label)

theorem build_spec_of_quotas {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k)
    (sameLabel : ∀ ⦃s t⦄, (graph A).Adj s t → label s = label t)
    (certified : ∀ i : Fin k,
      let B := restrict A (block A label i)
      originalTotal B w < 1 ∨ RefinedSurplusBlocks.QuotaSpec B w) :
    let α : ℝ := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    let law := familyLaw (by omega : 0 < 2*n) (build A w label)
    (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(weights w e : ℝ) := by
  let S := block A label
  have uniqueOwner : ∀ e ∈ graphEdges (graph A), 0 < weights w e →
      ((Finset.univ : Finset (Fin k)).filter fun i =>
        e ∈ graphEdges (restrictEdges (graph A) (S i))).card ≤ 1 := by
    intro e _ _
    apply Finset.card_le_one.mpr
    intro i left j right
    have inBlock {b : Fin k} (h : b ∈ (Finset.univ : Finset (Fin k)).filter fun i =>
        e ∈ graphEdges (restrictEdges (graph A) (S i))) : label e.1 = b := by
      have inside := (mem_graphEdges (restrictEdges (graph A) (S b)) e).mp (Finset.mem_filter.mp h).2
      exact (Finset.mem_filter.mp inside.2).2
    exact (inBlock left).symm.trans (inBlock right)
  have covers : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      ∀ p : SimplePath (graph A) s t, ∃ i, p.edges ⊆ S i := by
    intro s t _ path
    refine ⟨label s, ?_⟩
    have stays (i : Fin (path.edgeLength+1)) : label (path.vertex i) = label s := by
      induction i using Fin.induction with
      | zero => rw [path.source_eq]
      | succ i earlier => exact (sameLabel (path.adjacent i)).symm.trans earlier
    intro e inPath
    obtain ⟨i,rfl⟩ := (path.mem_edges e).mp inPath
    exact Finset.mem_filter.mpr ⟨(arcSet_value A).symm ▸ (mem_graphEdges (graph A) _).mpr (path.adjacent i),
      stays i.castSucc⟩
  simpa only [Nat.cast_one, mul_one, build, S] using
    RefinedSurplusBlocks.build_spec_of_quotas positive A w S uniqueOwner covers certified

theorem build_spec {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) :
    let α : ℝ := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    let law := familyLaw (by omega : 0 < 2*n) (build A w label)
    (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(weights w e : ℝ) := by
  apply build_spec_of_quotas positive A w label (compatible A w label verified)
  intro i
  rcases budget_spec A w label verified i with small | accepted
  · exact Or.inl small
  · exact Or.inr (SurplusExcessWire.family_spec _ w accepted)

open BinaryArithmetic (Bits)
open RationalGuardedLargeBudgetEdgeWire (Draw)

private def choices {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) :
    List (Finset (Edge n)) :=
  List.ofFn (build A w label)

def draw {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) : Option (Draw n) :=
  if check A w label then
    some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt (build A w label) trials) tape)
  else none

theorem draw_eq_choose {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (trials : Nat) (tape : Bits) :
    draw A w label trials tape =
      if check A w label then
        some (EncodedSolverBits.run (BinaryFamilySampler.choose (List.ofFn (build A w label)) trials) tape)
      else none := by
  unfold draw
  rw [BinaryFamilySampler.chooseAt_eq]

theorem draw_used {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (verified : check A w label = true) (trials : Nat) (tape : Bits)
    (enough : trials * FairBitWords.width (2*n) ≤ tape.length) :
    ∃ cut fee used, draw A w label trials tape = some (some ((cut,fee),(tape.drop used,used))) ∧
      used ≤ trials * FairBitWords.width (2*n) := by
  have length : (choices A w label).length = 2*n := by simp [choices]
  obtain ⟨cut,fee,used,result,limit⟩ := BinaryFamilySampler.choose_used (choices A w label) trials tape
    (by rwa [length])
  refine ⟨cut,fee,used,?_,by rwa [length] at limit⟩
  rw [draw_eq_choose, ite_eq_left verified]
  exact congrArg some result

theorem draw_valid {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true)
    {trials fee used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (found : draw A w label trials tape = some (some ((some cut,fee),(rest,used)))) :
    cut ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  let L := choices A w label
  have run : EncodedSolverBits.run (BinaryFamilySampler.choose L trials) tape =
      some ((some cut,fee),(rest,used)) := by simpa [draw_eq_choose, verified, L, choices] using found
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) run
  have inList := (BinaryFamilySampler.choose_supported L trials reached).1 cut (by simp)
  obtain ⟨slot, identity⟩ := List.mem_ofFn.mp inList
  have underLaw : cut ∈ (familyLaw (by omega : 0 < 2*n) (build A w label)).support := by
    unfold familyLaw
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨slot, (PMF.mem_support_uniformOfFinset_iff _ slot).mpr (Finset.mem_univ _), identity⟩
  exact (build_spec positive A w label verified).1 cut underLaw


private theorem countSlots {A : Type*} {T : Nat} (X : Fin T → A) (p : A → Prop) [DecidablePred p] :
    (List.ofFn X).countP (fun x => decide (p x)) =
      (Finset.univ.filter fun i => p (X i)).card := by
  classical
  let labels := List.finRange T
  have exact : labels.map X = List.ofFn X := by
    change (List.ofFn fun i : Fin T => i).map X = List.ofFn X
    simp only [List.map_ofFn, Function.comp_def]
  have all : labels.toFinset = Finset.univ := by ext i; simp [labels]
  rw [← exact, List.countP_map, ← all]
  exact (List.nodup_finRange T).card_eq_countP.symm

def observedCut {n : Nat} (result : Option (Draw n)) : Option (Finset (Edge n)) :=
  (result.join.map fun item => item.1.1).join

theorem draw_law {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) (trials : Nat) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map (fun tape => observedCut (draw A w label trials tape))
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ) := by
  let L := choices A w label
  let q := trials * FairBitWords.width (2*n)
  let law := (EncodedSolverBits.fairTape q).map (fun tape => observedCut (draw A w label trials tape))
  have length : L.length = 2*n := by simp [L,choices]
  have present : 0 < L.length := by rw [length]; omega
  have within : FiniteDrawTrees.Within q (BinaryFamilySampler.choose L trials) := by
    unfold q
    rw [← length]
    exact BinaryFamilySampler.choose_within L trials
  have drawn := congrArg (PMF.map (fun item : Option (Option (Finset (Edge n)) × Nat) =>
      (item.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape within (BinaryFamilySampler.choose_binary L trials))
  have lawEq : law = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    simpa [law, PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some,
      draw_eq_choose, verified, observedCut, L, choices] using drawn
  change law none = _ ∧ ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  rw [lawEq]
  refine ⟨?_, ?_⟩
  · exact (BinaryFamilySampler.choose_failure L present trials).trans (congrArg (fun m => BoundedBitRejection.law m trials none) length)
  intro e
  rw [BinaryFamilySampler.choose_marginal L present trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  apply (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans
  rw [length]
  change ((List.ofFn (build A w label)).countP (fun X => decide (e ∈ X)) : ℝ)/(2*n : Nat) ≤ _
  rw [countSlots, ← familyLaw_marginal (by omega : 0 < 2*n) (build A w label) e]
  exact (build_spec positive A w label verified).2 e

end DirectedFlowCutGap.LabelledSurplusDraw
