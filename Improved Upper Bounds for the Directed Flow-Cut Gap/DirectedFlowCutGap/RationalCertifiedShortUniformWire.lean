import DirectedFlowCutGap.RationalCertifiedShortUniformSearch
import DirectedFlowCutGap.RationalShortUniformWire

/-! Draw from the certified shorter family. An all-paid graph uses its
single cut directly, even on an empty tape. -/
namespace DirectedFlowCutGap.RationalCertifiedShortUniformWire

open scoped ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalShortUniformSearch (eligible)
open RationalCertifiedShortUniformSearch (constraints search search_all_paid search_spec)

private theorem found {n : Nat} (A : Adjacency n) (w : Weights n) : (search A w).isSome := by
  obtain ⟨L,result,_⟩ := search_spec A w
  exact Option.isSome_of_eq_some result

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  (search A w).get (found A w)

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ (constraints A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,selected,certificate⟩ := search_spec A w
  have read : cuts A w = L := Option.get_of_eq_some _ selected
  simpa only [read] using certificate

private theorem cuts_all_paid {n : Nat} (A : Adjacency n) (w : Weights n) (paid : constraints A w = ∅) :
    cuts A w = [eligible A w] := Option.get_of_eq_some _ (search_all_paid A w paid)

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n, if constraints A w = ∅ then some ((some (eligible A w),0),(tape,0))
      else EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape⟩

def tapeBudget {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) : Nat :=
  if constraints A w = ∅ then 0 else trials*FairBitWords.width (cuts A w).length

theorem draw_invalid {source : Bits} (malformed : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : draw source trials tape = none := by
  simp only [draw,malformed,Option.map_none]

theorem draw_all_paid {source tape : Bits} {trials n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (paid : constraints A w = ∅) :
    draw source trials tape = some ⟨n,some ((some (eligible A w),0),(tape,0))⟩ := by
  simp only [draw,decoded,Option.map_some,ite_eq_left paid]

theorem draw_used {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (trials : Nat) (tape : Bits) (enough : tapeBudget A w trials ≤ tape.length) :
    ∃ result fee used, draw source trials tape = some ⟨n,some ((result,fee),(tape.drop used,used))⟩ ∧
      used ≤ tapeBudget A w trials := by
  by_cases paid : constraints A w = ∅
  · exact ⟨some (eligible A w),0,0,by simpa only [List.drop_zero] using draw_all_paid decoded paid,Nat.zero_le _⟩
  · have fit : trials*FairBitWords.width (cuts A w).length ≤ tape.length := by
      simpa only [tapeBudget,ite_eq_right paid] using enough
    obtain ⟨result,fee,used,observed,bounded⟩ := BinaryFamilySampler.choose_used (cuts A w) trials tape fit
    refine ⟨result,fee,used,?_,?_⟩
    · simp only [draw,decoded,Option.map_some,ite_eq_right paid,observed]
    · simpa only [tapeBudget,ite_eq_right paid] using bounded

theorem draw_valid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    {trials fee used : Nat} {tape rest : Bits} {result : Option (Finset (Edge n))}
    (observed : draw source trials tape = some ⟨n,some ((result,fee),(rest,used))⟩) :
    ∀ X ∈ result, Good A w X ∧ X ⊆ eligible A w := by
  have safe := (cuts_spec A w).2.2.1
  by_cases paid : constraints A w = ∅
  · have selected : result = some (eligible A w) := by
      simpa [cutOutput,draw_all_paid decoded paid] using congrArg (cutOutput n) observed.symm
    intro X member
    have present : X ∈ cuts A w := by
      rw [cuts_all_paid A w paid]
      have same : eligible A w = X := by simpa [selected] using member
      exact List.mem_singleton.mpr same.symm
    exact safe X present
  · have played : EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape =
        some ((result,fee),(rest,used)) := by simpa [draw,decoded,paid] using observed
    have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) played
    obtain ⟨inside,_⟩ := BinaryFamilySampler.choose_supported (cuts A w) trials reached
    exact fun X selected => safe X (inside X selected)

noncomputable def rejection {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) : ℝ≥0∞ :=
  if constraints A w = ∅ then 0 else BoundedBitRejection.law (cuts A w).length trials none

theorem draw_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (trials : Nat) :
    let p := (EncodedSolverBits.fairTape (tapeBudget A w trials)).map (fun tape => cutOutput n (draw source trials tape))
    p none = rejection A w trials ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  classical
  let L := cuts A w
  let p := (EncodedSolverBits.fairTape (tapeBudget A w trials)).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have spec := cuts_spec A w
  by_cases paid : constraints A w = ∅
  · have pure : p = PMF.pure (some (eligible A w)) := by
      simp [p,tapeBudget,paid,EncodedSolverBits.fairTape,PMF.pure_map,draw_all_paid decoded paid,cutOutput]
    rw [pure]
    refine ⟨by simp [rejection,paid,PMF.pure_apply],fun e => ?_⟩
    have atom : FiniteAmplification.probability (PMF.pure (some (eligible A w))) (fun o => ∃ X ∈ o, e ∈ X) =
        if e ∈ eligible A w then 1 else 0 := by
      rw [FiniteAmplification.probability_eq_sum,Finset.sum_eq_single (some (eligible A w))]
      · simp
      · intro other _ unequal
        simp [PMF.pure_apply,unequal]
      · simp
    rw [atom]
    have marginal := spec.2.2.2 e
    rw [cuts_all_paid A w paid] at marginal
    by_cases member : e ∈ eligible A w <;> simpa [member] using marginal
  · have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    have visible (tape : Bits) : cutOutput n (draw source trials tape) =
        ((EncodedSolverBits.run (BinaryFamilySampler.choose L trials) tape).map (fun result => result.1.1)).join := by
      simp [draw,decoded,cutOutput,paid,L]
    have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
      simpa only [p,tapeBudget,ite_eq_right paid,PMF.map_comp,Function.comp_def,Option.map_map,
        Option.map_some,Option.join_some,visible,L] using law
    rw [same]
    refine ⟨by simpa only [rejection,ite_eq_right paid] using BinaryFamilySampler.choose_failure L spec.1 trials,
      fun e => ?_⟩
    rw [BinaryFamilySampler.choose_marginal L spec.1 trials (fun X => e ∈ X)]
    have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
    exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2.2 e)

end DirectedFlowCutGap.RationalCertifiedShortUniformWire
