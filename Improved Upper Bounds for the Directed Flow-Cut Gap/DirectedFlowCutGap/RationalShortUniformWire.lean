import DirectedFlowCutGap.RationalShortUniformSearch
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! Use the exact short-family search as a literal binary tape sampler. -/
namespace DirectedFlowCutGap.RationalShortUniformWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalShortUniformSearch (eligible search search_exists search_spec)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  (search A w).get (Option.isSome_iff_exists.mpr (search_exists A w))

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ (eligible A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,found⟩ := search_exists A w
  have read : cuts A w = L := Option.get_of_eq_some _ found
  simpa only [read] using search_spec A w found

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape⟩

theorem draw_invalid {source : Bits} (malformed : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : draw source trials tape = none := by
  simp only [draw,malformed,Option.map_none]

theorem draw_used {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (trials : Nat) (tape : Bits) (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ result paid used, draw source trials tape = some ⟨n,some ((result,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width (cuts A w).length := by
  obtain ⟨result,paid,used,observed,bounded⟩ := BinaryFamilySampler.choose_used (cuts A w) trials tape enough
  exact ⟨result,paid,used,by simp only [draw,decoded,Option.map_some,observed],bounded⟩

theorem draw_valid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {trials fee used : Nat} {tape rest : Bits} {result : Option (Finset (Edge n))}
    (found : draw source trials tape = some ⟨n,some ((result,fee),(rest,used))⟩) :
    ∀ X ∈ result, Good A w X ∧ X ⊆ eligible A w := by
  have played : EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape =
      some ((result,fee),(rest,used)) := by simpa [draw,decoded] using found
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) played
  obtain ⟨inside,_⟩ := BinaryFamilySampler.choose_supported (cuts A w) trials reached
  exact fun X selected => (cuts_spec A w).2.2.1 X (inside X selected)

theorem draw_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : Nat) :
    let L := cuts A w
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  let L := cuts A w
  let q := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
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
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2.2 e)

end DirectedFlowCutGap.RationalShortUniformWire
