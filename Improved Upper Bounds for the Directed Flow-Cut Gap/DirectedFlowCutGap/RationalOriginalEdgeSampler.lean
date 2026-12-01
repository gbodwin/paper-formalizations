import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.RationalNearUnitEdgeWire
import DirectedFlowCutGap.RationalResidualGuardedEdgeWire

/-! Use the short quota families when the original budget permits them and
the residual-budget sampler on other original graph frames. -/
namespace DirectedFlowCutGap.RationalOriginalEdgeSampler

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalNearUnitEdgeFamily (NearBudget)
open ExactFlowCutGap (efg)

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let total := originalTotal A w
  if 2 ≤ n ∧ total = 1 then RationalUnitBudgetEdgeFamily.cuts A w
  else if 2 ≤ n ∧ NearBudget n total then RationalNearUnitEdgeFamily.cuts A w
  else RationalResidualGuardedEdgeFamily.cuts A w

theorem cuts_unit {n : ℕ} (A : Adjacency n) (w : Weights n)
    (vertices : 2 ≤ n) (unit : originalTotal A w = 1) :
    cuts A w = RationalUnitBudgetEdgeFamily.cuts A w ∧ (cuts A w).length ≤ 2 * n := by
  have selected : cuts A w = RationalUnitBudgetEdgeFamily.cuts A w := by
    unfold cuts
    exact ite_eq_left ⟨vertices,unit⟩
  refine ⟨selected,?_⟩
  rw [selected]
  exact (RationalUnitBudgetEdgeFamily.cuts_spec (by omega) A w unit).2.1

theorem cuts_near {n : ℕ} (A : Adjacency n) (w : Weights n)
    (vertices : 2 ≤ n) (away : originalTotal A w ≠ 1) (near : NearBudget n (originalTotal A w)) :
    cuts A w = RationalNearUnitEdgeFamily.cuts A w ∧ (cuts A w).length ≤ 4 * n + 2 := by
  have selected : cuts A w = RationalNearUnitEdgeFamily.cuts A w := by
    unfold cuts
    rw [ite_eq_right (fun prior : 2 ≤ n ∧ originalTotal A w = 1 => away prior.2)]
    exact ite_eq_left ⟨vertices,near⟩
  refine ⟨selected,?_⟩
  rw [selected]
  exact (RationalNearUnitEdgeFamily.cuts_spec (by omega) A w near).2.1

theorem cuts_spec {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  dsimp only
  unfold cuts
  dsimp only
  split
  · rename_i unit
    obtain ⟨positive,_,valid,cap⟩ := RationalUnitBudgetEdgeFamily.cuts_original_factor unit.1 A w unit.2
    refine ⟨positive,valid,fun e => (cap e).trans ?_⟩
    gcongr
    norm_num
  · split
    · rename_i near
      obtain ⟨positive,_,valid,cap⟩ := RationalNearUnitEdgeFamily.cuts_original_factor near.1 A w near.2
      refine ⟨positive,valid,fun e => (cap e).trans ?_⟩
      gcongr
      norm_num
    · exact RationalResidualGuardedEdgeFamily.cuts_spec A w

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape⟩

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.parse source = none)
    (trials : ℕ) (tape : Bits) : draw source trials tape = none := by
  simp only [draw,MeasuredRescaleWire.unpack,invalid,Option.map_none]

theorem draw_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (trials : ℕ) (tape : Bits) (enough : trials * FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ result paid used, draw source trials tape = some ⟨n,some ((result,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials * FairBitWords.width (cuts A w).length := by
  obtain ⟨result,paid,used,observed,bounded⟩ := BinaryFamilySampler.choose_used (cuts A w) trials tape enough
  exact ⟨result,paid,used,by simp only [draw,decoded,Option.map_some,observed],bounded⟩

theorem draw_valid_and_paid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {trials paid used : ℕ} {tape rest : Bits} {result : Option (Finset (Edge n))}
    (found : draw source trials tape = some ⟨n,some ((result,paid),(rest,used))⟩) :
    (∀ X ∈ result, Good A w X) ∧
      paid ≤ BinaryFamilySampler.budget (cuts A w).length trials + BinaryFamilySampler.listCharge (cuts A w).length := by
  have played : EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape =
      some ((result,paid),(rest,used)) := by simpa [draw,decoded] using found
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) played
  obtain ⟨inside,work⟩ := BinaryFamilySampler.choose_supported (cuts A w) trials reached
  exact ⟨fun X selected => (cuts_spec A w).2.1 X (inside X selected),work⟩

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : ℕ) :
    let L := cuts A w
    let q := trials * FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let L := cuts A w
  let q := trials * FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
      (BinaryFamilySampler.choose_binary L trials))
  have visible (tape : Bits) : cutOutput n (draw source trials tape) =
      ((EncodedSolverBits.run (BinaryFamilySampler.choose L trials) tape).map (fun result => result.1.1)).join := by
    simp [draw,decoded,cutOutput,L]
  have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    simpa only [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,visible,L] using law
  rw [same]
  have spec := cuts_spec A w
  refine ⟨BinaryFamilySampler.choose_failure L spec.1 trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L spec.1 trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) := by
    positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2 e)

/-- Record family lookup and sampling on every tape through the last reached
instruction. Decoding the graph and constructing the family have separate costs. -/
def drawWithFee (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) × ℕ :=
  match MeasuredRescaleWire.unpack source with
  | none => (none,0)
  | some ⟨n,A,w⟩ =>
    let reached := MeasuredFamilySampler.draw (cuts A w) trials tape
    (some ⟨n,reached.1⟩,reached.2)

theorem drawWithFee_value (source : Bits) (trials : ℕ) (tape : Bits) :
    (drawWithFee source trials tape).1 = draw source trials tape := by
  unfold drawWithFee draw
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [MeasuredFamilySampler.draw_eq,Option.map_some]

theorem drawWithFee_paid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : ℕ) (tape : Bits) :
    (drawWithFee source trials tape).2 ≤
      BinaryFamilySampler.budget (cuts A w).length trials + BinaryFamilySampler.listCharge (cuts A w).length := by
  unfold drawWithFee
  rw [decoded]
  exact MeasuredFamilySampler.draw_paid _ _ _

theorem drawWithFee_complete {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {trials paid used : ℕ} {tape rest : Bits} {result : Option (Finset (Edge n))}
    (played : EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape =
      some ((result,paid),(rest,used))) :
    (drawWithFee source trials tape).2 = paid := by
  unfold drawWithFee
  rw [decoded]
  apply MeasuredFamilySampler.draw_complete_fee
  rw [MeasuredFamilySampler.draw_eq]
  exact played

end DirectedFlowCutGap.RationalOriginalEdgeSampler
