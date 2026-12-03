import DirectedFlowCutGap.ConservativePotential
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.MeasuredDirectDemandClosure
import DirectedFlowCutGap.ExactFourCycleEdgeFactor

/-! Check a supplied common-period potential against the original rational
arc lengths. A passing certificate avoids exact-factor cut enumeration. -/
namespace DirectedFlowCutGap.PotentialBandCut

open scoped NNReal NNRat BigOperators
open BinaryArithmetic
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)

variable {n period : Nat}

private def arcValid (A : Vector (Vector Bool n) n) (w : Weights n)
    (potential : Fin n → Nat) (period : Nat) (u v : Fin n) : Bool :=
  let a := potential u
  let b := potential v
  let length := w[u.val][v.val]
  !A[u.val][v.val] || (decide (a ≤ b) &&
    decide (period*value length.num = (b-a)*value length.den))

def valid (A : Vector (Vector Bool n) n) (w : Weights n)
    (potential : Fin n → Nat) (period : Nat) : Bool :=
  decide (0 < period) &&
    (List.finRange n).all (fun u => (List.finRange n).all (fun v => arcValid A w potential period u v))

theorem valid_spec {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    (certified : valid A w potential period = true) :
    0 < period ∧
      (∀ e ∈ graphEdges (graph A), potential e.1 ≤ potential e.2) ∧
      (∀ e ∈ graphEdges (graph A),
        (period : ℝ≥0)*weights w e = ((potential e.2-potential e.1 : Nat) : ℝ≥0)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at certified
  have actual (e : Fin n × Fin n) (listed : e ∈ graphEdges (graph A)) :
      potential e.1 ≤ potential e.2 ∧
        period*value w[e.1.val][e.2.val].num = (potential e.2-potential e.1)*value w[e.1.val][e.2.val].den := by
    have accepted := certified.2 e.1 (List.mem_finRange _) e.2 (List.mem_finRange _)
    have edge : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp listed
    simpa only [arcValid,edge,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] using accepted
  refine ⟨certified.1, fun e h => (actual e h).1,?_⟩
  intro e listed
  let length := w[e.1.val][e.2.val]
  have den : (0 : ℝ≥0) < value length.den := by exact_mod_cast length.den_pos
  change (period : ℝ≥0)*(((value length.num : ℚ≥0)/value length.den : ℚ≥0) : ℝ≥0) =
    ((potential e.2-potential e.1 : Nat) : ℝ≥0)
  rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,← mul_div_assoc,div_eq_iff den.ne']
  exact_mod_cast (actual e listed).2

private def separatedPairs (potential : Fin n → Nat) (period : Nat) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun s => (List.finRange n).map (fun t => (s,t))).filter
    (fun (s,t) => decide (potential s+period ≤ potential t))

private theorem mem_separatedPairs (potential : Fin n → Nat) (period : Nat) (s t : Fin n) :
    (s,t) ∈ separatedPairs potential period ↔ potential s+period ≤ potential t := by
  have listed : (s,t) ∈ (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u,v))) :=
    List.mem_flatMap.mpr ⟨s,List.mem_finRange _,List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩⟩
  simp only [separatedPairs,List.mem_filter,listed,true_and,decide_eq_true_eq]

private def emptyAccepted (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (period : Nat) : Bool :=
  (MeasuredDirectDemandClosure.packedChecks A (separatedPairs potential period) (DirectDemandWire.mask ∅)).1

private theorem emptyAccepted_value {A : Vector (Vector Bool n) n} {w : Weights n}
    {potential : Fin n → Nat} (certified : valid A w potential period = true) :
    emptyAccepted A potential period = true ↔
      IsIntegralEdgeCut (graph A) ∅ (edgeThresholdDemands (graph A) (weights w)) := by
  obtain ⟨positive,monotone,exactLength⟩ := valid_spec certified
  unfold emptyAccepted
  rw [MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value]
  constructor
  · intro checked s t demand path
    exact checked s t ((mem_separatedPairs potential period s t).mpr
      ((threshold_pair_iff A potential positive (weights w) monotone exactLength ⟨path⟩).mp demand)) path
  · intro checked s t separated path
    exact checked s t ((threshold_pair_iff A potential positive (weights w) monotone exactLength ⟨path⟩).mpr
      ((mem_separatedPairs potential period s t).mp separated)) path

def exactFactor (A : Vector (Vector Bool n) n) (w : Weights n) (potential : Fin n → Nat)
    (period : Nat) : Option Nat :=
  if valid A w potential period then some (if emptyAccepted A potential period then 0 else 1) else none

theorem exactFactor_spec {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    {k : Nat} (result : exactFactor A w potential period = some k) :
    k = RationalInstanceEdgeFactor.least A w := by
  unfold exactFactor at result
  split at result
  · rename_i certified
    obtain ⟨positive,monotone,exactLength⟩ := valid_spec certified
    have oneFactor : HasEdgeRoundingFactor (graph A) (weights w) 1 :=
      factor_one A potential positive (weights w) monotone
        (fun e actual => (exactLength e actual).ge)
        (fun _ _ demand reachable =>
          (threshold_pair_iff A potential positive (weights w) monotone exactLength reachable).mp demand)
    have upper : RationalInstanceEdgeFactor.least A w ≤ 1 :=
      RationalInstanceEdgeFactor.least_le_of_factor A w 1 (by simpa only [Nat.cast_one] using oneFactor)
    have empty : emptyAccepted A potential period = true ↔ RationalInstanceEdgeFactor.least A w = 0 :=
      ((emptyAccepted_value certified).trans (RationalInstanceEdgeFactor.emptyCutAccepted_iff A w).symm).trans
        (RationalInstanceEdgeFactor.emptyCutAccepted_zero A w)
    by_cases zero : emptyAccepted A potential period = true
    · simp only [zero,ite_true,Option.some.injEq] at result
      exact result.symm.trans (empty.mp zero).symm
    · simp only [zero,Bool.false_eq_true,ite_false,Option.some.injEq] at result
      have nonzero : RationalInstanceEdgeFactor.least A w ≠ 0 := fun gone => zero (empty.mpr gone)
      exact result.symm.trans (by omega)
  · contradiction

def checkedFamily (A : Vector (Vector Bool n) n) (w : Weights n) (potential : Fin n → Nat)
    (period : Nat) : Option (List (Finset (Fin n × Fin n))) :=
  if valid A w potential period then
    some (if emptyAccepted A potential period then [∅] else fastFamily A potential period)
  else none

theorem checkedFamily_spec {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    {family : List (Finset (Fin n × Fin n))} (result : checkedFamily A w potential period = some family) :
    let G := graph A
    0 < family.length ∧ family.length ≤ 2*(n+1) ∧
      (∀ X ∈ family, X ⊆ graphEdges G ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G (weights w))) ∧
      ∀ e ∈ graphEdges G,
        (family.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
          2*(family.length : ℝ≥0)*weights w e := by
  dsimp only
  unfold checkedFamily at result
  split at result
  · rename_i certified
    obtain ⟨positive,monotone,exactLength⟩ := valid_spec certified
    by_cases zero : emptyAccepted A potential period = true
    · simp only [zero,ite_true,Option.some.injEq] at result
      subst family
      have clear := (emptyAccepted_value certified).mp zero
      refine ⟨by simp,by simp; omega,?_,?_⟩
      · intro X chosen
        obtain rfl := List.mem_singleton.mp chosen
        exact ⟨Finset.empty_subset _,clear⟩
      · intro e _
        simp
    · simp only [zero,Bool.false_eq_true,ite_false,Option.some.injEq] at result
      subst family
      rw [fastFamily_eq A potential positive]
      have horizon := short_horizon A potential positive
      refine ⟨horizon.1,horizon.2,?_,?_⟩
      · intro X chosen
        exact short_cuts_demands A potential positive _
          (fun _ _ demand reached =>
            (threshold_pair_iff A potential positive (weights w) monotone exactLength reached).mp demand) chosen
      · intro e listed
        obtain ⟨u,v⟩ := e
        exact short_marginal A potential positive u v (monotone (u,v) listed)
          (weights w (u,v)) (exactLength (u,v) listed).ge
  · contradiction

/-- For four or more vertices and original total weight above one,
the exact universal factor absorbs the compression's factor of two. -/
theorem checkedFamily_original_factor {A : Vector (Vector Bool n) n} {w : Weights n}
    {potential : Fin n → Nat} {family : List (Finset (Fin n × Fin n))}
    (result : checkedFamily A w potential period = some family) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w)) :
    ∀ e ∈ graphEdges (graph A), (family.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family.length : ℝ≥0)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*
        weights w e := by
  have cap := (checkedFamily_spec result).2.2.2
  have factor := ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt vertices large
  have factorCast : (2 : ℝ≥0) ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) := by
    exact_mod_cast factor
  intro e listed
  refine (cap e listed).trans ?_
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [mul_comm (2 : ℝ≥0)]
  exact mul_le_mul_of_nonneg_left factorCast bot_le

end DirectedFlowCutGap.PotentialBandCut
