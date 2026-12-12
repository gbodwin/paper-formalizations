import DirectedFlowCutGap.RationalInstanceConstrainedUniform
import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.BinaryFamilySampler
import DirectedFlowCutGap.FiniteAmplification
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! Draw from the uniform family computed at the least original-instance factor. -/
namespace DirectedFlowCutGap.RationalCountedUniformWire

open scoped NNRat NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalShortUniformSearch (eligible)
open RationalInstanceConstrainedUniform (constraints searchAtByCounts searchAtByCounts_spec)

abbrev Draw (n : Nat) := Option ((Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape)

def family {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  searchAtByCounts A w (RationalDirectInstanceFactor.evaluate A w)

theorem family_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let factor := RationalInstanceEdgeFactor.least A w
    ∃ L, family A w = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w factor).card+1 ∧
      (∀ C ∈ L, Good A w C ∧ C ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(factor : ℝ)*(originalWeight A w e : ℝ) := by
  simpa only [family,RationalDirectInstanceFactor.evaluate_eq] using
    searchAtByCounts_spec A w _ (RationalInstanceEdgeFactor.least_valid A w)

def draw {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits) : Draw n :=
  (family A w).bind fun L => EncodedSolverBits.run (BinaryFamilySampler.choose L trials) tape

def drawSource (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map fun ⟨n,A,w⟩ => ⟨n,draw A w trials tape⟩, parsed.2)

theorem drawSource_decoded {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (trials : Nat) (tape : Bits) :
    (drawSource source trials tape).1 = some ⟨n,draw A w trials tape⟩ := by
  simp only [drawSource,MeasuredRescaleWire.unpackPaid_value,decoded,Option.map_some]

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : (drawSource source trials tape).1 = none := by
  simp only [drawSource,MeasuredRescaleWire.unpackPaid_value,invalid,Option.map_none]

theorem draw_used {n : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : family A w = some L) (trials : Nat) (tape : Bits)
    (enough : trials*FairBitWords.width L.length ≤ tape.length) :
    ∃ result fee used, draw A w trials tape = some ((result,fee),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width L.length := by
  simpa only [draw,accepted,Option.bind_some] using BinaryFamilySampler.choose_used L trials tape enough

theorem draw_valid {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    {C : Finset (Edge n)} {fee used : Nat} {rest : Bits}
    (observed : draw A w trials tape = some ((some C,fee),(rest,used))) :
    Good A w C ∧ C ⊆ eligible A w := by
  obtain ⟨L,accepted,_,_,valid,_⟩ := family_spec A w
  rw [draw,accepted,Option.bind_some] at observed
  exact valid C ((BinaryFamilySampler.choose_supported L trials
    (EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) observed)).1 C (by simp))

theorem draw_law {n : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : family A w = some L) (trials : Nat) :
    let factor := RationalInstanceEdgeFactor.least A w
    let p := (EncodedSolverBits.fairTape (trials*FairBitWords.width L.length)).map (fun tape =>
      ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        2*(factor : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨R,found,nonempty,_,_,marginals⟩ := family_spec A w
  rw [accepted,Option.some.injEq] at found
  subst R
  let p := (EncodedSolverBits.fairTape (trials*FairBitWords.width L.length)).map (fun tape =>
    ((draw A w trials tape).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have drawLaw := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) =>
      (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [p,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,
      draw,accepted,Option.bind_some] using drawLaw
  rw [law]
  refine ⟨BinaryFamilySampler.choose_failure L nonempty trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginals e)

theorem tapeBudget_le {n : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : family A w = some L) (trials : Nat) :
    trials*FairBitWords.width L.length ≤
      trials*FairBitWords.width ((constraints A w (RationalInstanceEdgeFactor.least A w)).card+1) := by
  obtain ⟨R,found,positive,bounded,_⟩ := family_spec A w
  rw [accepted,Option.some.injEq] at found
  subst R
  unfold FairBitWords.width
  have logs : L.length.log2 ≤ ((constraints A w (RationalInstanceEdgeFactor.least A w)).card+1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero _)).mpr ((Nat.log2_self_le (Nat.ne_of_gt positive)).trans bounded)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right logs _)

theorem drawSource_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    {L : List (Finset (Edge n))} (accepted : family A w = some L) (trials : Nat) :
    let p := (EncodedSolverBits.fairTape (trials*FairBitWords.width L.length)).map (fun tape =>
      RationalGuardedLargeBudgetEdgeWire.cutOutput n (drawSource source trials tape).1)
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  have visible (tape : Bits) : RationalGuardedLargeBudgetEdgeWire.cutOutput n
      (drawSource source trials tape).1 = ((draw A w trials tape).map (fun r => r.1.1)).join := by
    simp [drawSource_decoded decoded,RationalGuardedLargeBudgetEdgeWire.cutOutput]
  dsimp only
  simp only [visible]
  obtain ⟨failure,marginal⟩ := draw_law A w accepted trials
  refine ⟨failure,fun e => (marginal e).trans ?_⟩
  have factor := Nat.cast_le (α := ℝ).mpr (RationalInstanceEdgeFactor.least_le_original_factor A w)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor (by norm_num)) (by positivity)

end DirectedFlowCutGap.RationalCountedUniformWire
