import DirectedFlowCutGap.MeasuredCheckedCorridor
import DirectedFlowCutGap.RationalCheckedFactorScan
import DirectedFlowCutGap.WeakDecompositionHeavyPathCut

/-! Scan from the original graph frame and a positive binary multiplier.
A deterministic threshold cut suffices once the trial price factor
covers the maximum simple path length. -/
namespace DirectedFlowCutGap.MeasuredCheckedFactorWire

open scoped BigOperators NNRat NNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal Good)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard (corridorAdjacency clippedGuard)
open MeasuredCheckedCorridor (Proposal)
open RationalCheckedFactorScan (scan scan_some scan_paid scan_hit)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpackPaid_paid unpackBudget)
open RationalCheckedCorridorOracle (validate validate_iff cuts_complete)
open NNRatStoredBounds (Bounded)
open ExactFlowCutGap (efg heavyEdges mem_heavyEdges)

abbrev Oracle := ∀ (n : ℕ), Adjacency n → Weights n → ℕ → Proposal n
abbrev Output := Σ n, ℕ × List (Finset (Edge n))

private def listOfCut {n : ℕ} (X : Finset (Edge n)) : {es : List (Edge n) // es.length ≤ n*n} :=
  ⟨(RetainedTapeInput.allPairs n).filter fun e => decide (e ∈ X),by
    exact (List.length_filter_le _ _).trans (by simp [RetainedTapeInput.allPairs])⟩

private theorem listOfCut_value {n : ℕ} (X : Finset (Edge n)) :
    (listOfCut X).val.toFinset = X := by
  ext e
  simp [listOfCut,RetainedTapeInput.mem_allPairs]

def threshold {n : ℕ} (A : Adjacency n) (w : Weights n) (b : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => A[e.1.val][e.2.val] &&
    decide (1 ≤ (b : ℚ≥0)*originalWeight A w e)

private theorem threshold_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (b : ℕ) :
    threshold A w b = heavyEdges (graph A) (weights w) (b : ℝ) := by
  ext e
  simp only [threshold,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,
    decide_eq_true_eq,mem_heavyEdges,mem_graphEdges]
  change (graph A).Adj e.1 e.2 ∧ _ ↔ _
  apply and_congr_right
  intro actual
  have same : (originalWeight A w e : ℝ≥0) = weights w e := by
    rw [originalWeight_eq,actualEdgeWeight_of_adj _ _ actual]
  rw [← same]
  norm_cast

theorem threshold_passes {n b : ℕ} (enough : n-1 ≤ b) (A : Adjacency n)
    (w : Weights n) (c : Edge n → ℚ≥0) :
    validate A w b c (threshold A w b) = true := by
  apply (validate_iff ..).mpr
  constructor
  · rw [threshold_eq]
    have hit := ExactFlowCutGap.heavyEdges_cut_of_avoiding_path_bound (graph A) (weights w)
      (b : ℝ) (Nat.cast_nonneg _) (by
        intro s t _ p _
        have short := p.edgeLength_lt_card
        rw [Fintype.card_fin] at short
        rw [p.card_edges]
        exact_mod_cast (show p.edgeLength ≤ b by omega))
    exact ⟨fun e h => ((mem_heavyEdges _ _ _ _).mp h).1,
      fun s t d => hit s t ((demands_iff A w (s,t)).mp d)⟩
  · let X := threshold A w b
    calc
      (∑ e ∈ X,c e) ≤ ∑ e ∈ X,(b : ℚ≥0)*(c e*originalWeight A w e) := by
        apply Finset.sum_le_sum
        intro e mem
        have lower := of_decide_eq_true (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp mem).2).2
        calc
          c e = c e*1 := (mul_one _).symm
          _ ≤ c e*((b : ℚ≥0)*originalWeight A w e) := mul_le_mul_of_nonneg_left lower zero_le
          _ = _ := by ring
      _ ≤ ∑ e,(b : ℚ≥0)*(c e*originalWeight A w e) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := (Finset.mul_sum ..).symm

/-- The threshold branch counts the n² inspected coordinates. Earlier
trials use the proposal's fee. These units exclude host layout costs. -/
def safe (oracle : Oracle) : Oracle := fun n B q b c =>
  if n-1 ≤ b then (listOfCut (threshold B q b),n*n) else oracle n B q b c

def trial {n : ℕ} (A : Adjacency n) (w : Weights n) (m : ℕ) (oracle : Oracle) (a : ℕ) :=
  MeasuredCheckedCorridor.run A w a m
    (safe oracle n (corridorAdjacency A w a) (processed (a*m) w) (5*a))

def run (source multiplier : Bits) (oracle : Oracle) : Option Output × ℕ :=
  let read := unpackPaid source
  match read.1 with
  | none => (none,read.2+3)
  | some ⟨n,(A,w)⟩ =>
    let m := value multiplier
    if 0 < m then
      let result := scan (trial A w m oracle) n
      (result.1.map (fun pair => ⟨n,pair⟩),read.2+result.2+5)
    else (none,read.2+4)

theorem run_sound {source multiplier : Bits} {oracle : Oracle} {out : Output}
    (ok : (run source multiplier oracle).1 = some out) :
    ∃ (A : Adjacency out.1) (w : Weights out.1),
      unpack source = some ⟨out.1,(A,w)⟩ ∧
      let m := value multiplier
      let a := out.2.1
      let L := out.2.2
      0 < m ∧ 0 < a ∧ a ≤ out.1 ∧
      (∀ j, 0 < j → j < a → (trial A w m oracle j).1 = none) ∧
      0 < L.length ∧
      L.length ≤ 2*(out.1*m)*(⌈RationalWeakFamily.edgeMagnitude (out.1*(out.1*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  cases parsed : (unpackPaid source).1 with
  | none => simp [run,parsed] at ok
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    by_cases positive : 0 < value multiplier
    · simp only [run,parsed,positive,ite_true] at ok
      obtain ⟨⟨a,L⟩,seen,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨pos,bound,hit,minimal⟩ := scan_some (trial A w (value multiplier) oracle) n seen
      exact ⟨A,w,(unpackPaid_value source).symm.trans parsed,positive,pos,bound,minimal,
        MeasuredCheckedCorridor.run_sound (pos.trans_le bound) positive A w pos bound _ hit⟩
    · simp [run,parsed,positive] at ok

private theorem trial_hit {n : ℕ} (A : Adjacency n) (w : Weights n) (m a : ℕ) (oracle : Oracle)
    (passes : let B := corridorAdjacency A w a
              let q := processed (a*m) w
              ∀ c, validate B q (5*a) c (safe oracle n B q (5*a) c).1.val.toFinset = true) :
    ∃ L, (trial A w m oracle a).1 = some L := by
  let suggest := safe oracle n (corridorAdjacency A w a) (processed (a*m) w) (5*a)
  unfold trial
  rw [MeasuredCheckedCorridor.run_eq]
  exact cuts_complete A w a m (MeasuredCheckedCorridor.reported A w a m suggest) passes

theorem run_total {source multiplier : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (vertices : 0 < n)
    (positive : 0 < value multiplier) (oracle : Oracle) :
    ∃ a L, (run source multiplier oracle).1 = some ⟨n,(a,L)⟩ ∧ a ≤ max 1 ((n-1+4)/5) := by
  let j := max 1 ((n-1+4)/5)
  have pos : 0 < j := by unfold j; omega
  have bound : j ≤ n := by unfold j; omega
  have enough : n-1 ≤ 5*j := by unfold j; omega
  obtain ⟨L,passed⟩ := trial_hit A w (value multiplier) j oracle (by
    intro B q c
    simp only [safe,enough,ite_true,listOfCut_value]
    exact threshold_passes enough B q c)
  obtain ⟨a,L,selected,small⟩ := scan_hit (trial A w (value multiplier) oracle) n pos bound passed
  exact ⟨a,L,by simp only [run,unpackPaid_value,parsed,positive,ite_true,selected,Option.map_some],small⟩

/-- Each certified price factor suffices for this proposal routine at
every price on that instance. The interface itself imposes no such law. -/
def Correct (oracle : Oracle) : Prop :=
  ∀ n B q b, HasEdgeRoundingFactor (graph (n := n) B) (weights q) (b : ℕ) →
    ∀ c, validate B q b c (oracle n B q b c).1.val.toFinset = true

def exhaustive : Oracle := fun _ B q _ c => (listOfCut (RationalExactEdgeOracle.run B q c),1)

theorem exhaustive_correct : Correct exhaustive := by
  intro n B q b cert c
  simp only [exhaustive,listOfCut_value]
  apply (validate_iff ..).mpr
  exact RationalExactEdgeOracle.run_spec B q c (b : ℚ≥0) (by simpa only [NNRat.cast_natCast] using cert)

theorem run_original {source multiplier : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (vertices : 2 ≤ n)
    (positive : 0 < value multiplier) (unit : 1 ≤ originalTotal A w)
    (accepted : clippedGuard A w (efg n (totalEdgeWeight (graph A) (weights w))) (value multiplier) = true)
    (oracle : Oracle) (correct : Correct oracle) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    let m := value multiplier
    ∃ a L, (run source multiplier oracle).1 = some ⟨n,(a,L)⟩ ∧ a ≤ f ∧
      0 < L.length ∧
      L.length ≤ 2*(n*m)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (f : ℝ) * (weights w e : ℝ) := by
  let f := efg n (totalEdgeWeight (graph A) (weights w))
  let m := value multiplier
  have enough : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← RationalTunableEdgeFamily.originalTotal_value]
    exact_mod_cast unit
  have pos : 0 < f := ExactFlowCutGap.efg_pos_of_big_budget vertices enough
  have bound : f ≤ n := (ExactFlowCutGap.efg_le_path_length n _).trans (Nat.sub_le ..)
  have cert := RationalQuadraticCorridorGuard.clippedGuard_factor_of_upper
    vertices positive A w unit le_rfl accepted
  obtain ⟨L,passed⟩ := trial_hit A w m f oracle (by
    intro B q c
    by_cases short : n-1 ≤ 5*f
    · simp only [safe,short,ite_true,listOfCut_value]
      exact threshold_passes short B q c
    · simp only [safe,ite_eq_right short]
      exact correct n B q (5*f) cert c)
  obtain ⟨a,L,selected,small⟩ := scan_hit (trial A w m oracle) n pos bound passed
  obtain ⟨aPos,inside,hit,_⟩ := scan_some (trial A w m oracle) n selected
  obtain ⟨present,length,valid,marginal⟩ := MeasuredCheckedCorridor.run_sound
    (aPos.trans_le inside) positive A w aPos inside _ hit
  unfold m at selected
  have output : (run source multiplier oracle).1 = some ⟨n,(a,L)⟩ := by
    simp only [run,unpackPaid_value,parsed,positive,ite_true,selected,Option.map_some]
  refine ⟨a,L,output,small,present,length,valid,fun e => (marginal e).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small)
    (by norm_num)) (NNReal.coe_nonneg _)

def trialsBudget {n : ℕ} (A : Adjacency n) (w : Weights n) (m input cap : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, MeasuredCheckedCorridor.budget A w (i+1) m input (max cap (n*n))

def budget (source multiplier : Bits) (cap : ℕ) : ℕ :=
  let parsed := unpack source
  unpackBudget ((parsed.map Sigma.fst).getD 0) source.length +
    ((parsed.map fun ⟨_,(A,w)⟩ => trialsBudget A w (value multiplier) source.length cap).getD 0)+5

theorem run_paid (source multiplier : Bits) (oracle : Oracle) {cap : ℕ}
    (paid : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n), unpack source = some ⟨n,(A,w)⟩ →
      let m := value multiplier
      ∀ a, 0 < a → a ≤ n → 5*a < n-1 → ∀ c,
        (∀ e, Bounded (c e) (MeasuredCheckedCorridor.query A w a m source.length)) →
        (oracle n (corridorAdjacency A w a) (processed (a*m) w) (5*a) c).2 ≤ cap) :
    (run source multiplier oracle).2 ≤ budget source multiplier cap := by
  have parser := unpackPaid_paid source
  cases parsed : (unpackPaid source).1 with
  | none =>
    have known := (unpackPaid_value source).symm.trans parsed
    simp only [parsed,Option.map_none,Option.getD_none] at parser
    simp only [run,parsed,budget,known,Option.map_none,Option.getD_none]
    omega
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have known := (unpackPaid_value source).symm.trans parsed
    have fields := (MeasuredRescaleWire.unpack_fields known).2
    simp only [parsed,Option.map_some,Option.getD_some] at parser
    simp only [run,parsed,budget,known,Option.map_some,Option.getD_some]
    split
    · refine Nat.add_le_add_right (Nat.add_le_add parser ?_) _
      apply scan_paid _ _ (fun a => MeasuredCheckedCorridor.budget A w a
        (value multiplier) source.length (max cap (n*n)))
      intro a pos bound
      apply MeasuredCheckedCorridor.run_paid _ _ _ _ _ fields
      intro c fits
      by_cases short : n-1 ≤ 5*a
      · simp only [safe,short,ite_true]
        exact le_max_right ..
      · simp only [safe,ite_eq_right short]
        exact (paid n A w known a pos bound (lt_of_not_ge short) c fits).trans (le_max_left ..)
    · omega

end DirectedFlowCutGap.MeasuredCheckedFactorWire
