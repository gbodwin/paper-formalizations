import DirectedFlowCutGap.PaidResidualAlignedFamily
import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! Prefer a checked vertex-sized family and retain a total factor-eight fallback. -/
namespace DirectedFlowCutGap.GuardedAlignedEdgeFamily

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)

def short {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  match DistancePotentialCover.Grouped.edgeCheckedAlignedFamily A w with
  | some family => some family
  | none =>
    match DistancePotentialCover.Compatible.checkedAlignedAtOriginal A A w with
    | some family => some family
    | none => PaidResidualAlignedFamily.build A w

theorem short_sound {n : Nat} (A : Adjacency n) (w : Weights n)
    {family : List (Finset (Edge n))} (chosen : short A w = some family) :
    family.length = n+1 ∧ (∀ X ∈ family, Good A w X) ∧
      ∀ e ∈ graphEdges (graph A), (family.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : Nat)*(8*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0))*weights w e := by
  cases old : DistancePotentialCover.Grouped.edgeCheckedAlignedFamily A w with
  | none =>
    cases compatible : DistancePotentialCover.Compatible.checkedAlignedAtOriginal A A w with
    | none => exact PaidResidualAlignedFamily.build_sound A w (by simpa [short, old, compatible] using chosen)
    | some found =>
      have same : found = family := by simpa [short, old, compatible] using chosen
      subst family
      exact DistancePotentialCover.Compatible.checkedAlignedAtOriginal_sound A A w compatible
  | some original =>
    have same : original = family := by simpa [short, old] using chosen
    obtain ⟨length, valid, marginal⟩ :=
      DistancePotentialCover.Grouped.edgeCheckedAlignedFamily_sound A w old
    subst family
    refine ⟨length, ?_, marginal⟩
    intro X member
    obtain ⟨actual, cut⟩ := valid X member
    exact ⟨actual, fun s t demand => cut s t ((demands_iff A w (s,t)).mp demand)⟩

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  match short A w with
  | some family => family
  | none => RationalOriginalEdgeSampler.cuts A w

theorem cuts_short {n : Nat} (A : Adjacency n) (w : Weights n)
    {family : List (Finset (Edge n))} (chosen : short A w = some family) :
    cuts A w = family ∧ (cuts A w).length = n+1 := by
  simp [cuts, chosen, (short_sound A w chosen).1]

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let family := cuts A w
    0 < family.length ∧ (∀ X ∈ family, Good A w X) ∧
      ∀ e, (family.countP (fun X => decide (e ∈ X)) : ℝ) / (family.length : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  cases chosen : short A w with
  | none =>
    simpa [cuts, chosen] using RationalOriginalEdgeSampler.cuts_spec A w
  | some family =>
    obtain ⟨length, valid, cap⟩ := short_sound A w chosen
    have positive : 0 < family.length := length ▸ Nat.zero_lt_succ n
    simp only [cuts, chosen]
    refine ⟨positive, valid, fun e => ?_⟩
    by_cases actual : e ∈ graphEdges (graph A)
    · have weight := originalWeight_eq A w e
      rw [actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)] at weight
      have weightReal : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
        congrArg (fun q : ℝ≥0 => (q : ℝ)) weight
      have capReal : (family.countP (fun X => decide (e ∈ X)) : ℝ) ≤
          (n+1 : Nat)*(8*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ))*weights w e := by
        exact_mod_cast cap e actual
      apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < family.length)).mpr
      rw [length, weightReal]
      exact capReal.trans_eq (by ring)
    · have absent : family.countP (fun X => decide (e ∈ X)) = 0 :=
        List.countP_eq_zero.mpr (fun X member => by
          simpa only [decide_eq_true_eq] using fun included => actual ((valid X member).1 included))
      rw [absent, Nat.cast_zero, zero_div]
      positivity

end DirectedFlowCutGap.GuardedAlignedEdgeFamily
