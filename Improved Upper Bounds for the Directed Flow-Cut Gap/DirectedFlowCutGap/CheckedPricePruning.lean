import DirectedFlowCutGap.MeasuredAutomaticSearchTrial

/-! Remove a set of arcs from the candidate list whenever no affordable
valid cut can contain them. A rejected proposal may change, but every
acceptance decision and every accepted cut remain identical. -/
namespace DirectedFlowCutGap.CheckedPricePruning

open scoped NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge selectAvoiding select_minimum selectAvoiding_unchanged_when_allowed)
open RationalCheckedCorridorOracle (validate validate_iff)
open RationalWeakFamily (penalizedCosts penalized_potential penalized_accepted)

variable {n : ℕ}

def choose (A : Adjacency n) (w : Weights n) (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    Finset (Edge n) :=
  (selectAvoiding A (demands A w) avoid c).getD ∅

def accepted (A : Adjacency n) (w : Weights n) (b : ℕ) (c : Edge n → ℚ≥0) (X : Finset (Edge n)) :
    Option (Finset (Edge n)) :=
  if validate A w b c X then some X else none

theorem minimum_passes {A : Adjacency n} {w : Weights n} {b : ℕ} {c : Edge n → ℚ≥0}
    {X : Finset (Edge n)} (ok : validate A w b c X = true) :
    ∃ Y, selectAvoiding A (demands A w) ∅ c = some Y ∧ validate A w b c Y = true := by
  obtain ⟨⟨actual,cut⟩,paid⟩ := (validate_iff ..).mp ok
  obtain ⟨Y,hit,edges,separates,cheap⟩ := select_minimum A (demands A w) c actual cut
  exact ⟨Y,hit,(validate_iff ..).mpr ⟨⟨edges,separates⟩,cheap.trans paid⟩⟩

theorem prune (A : Adjacency n) (w : Weights n) (b : ℕ) (c : Edge n → ℚ≥0)
    (avoid : Finset (Edge n))
    (excluded : ∀ X, validate A w b c X = true → Disjoint X avoid) :
    accepted A w b c (choose A w avoid c) =
      accepted A w b c (RationalExactEdgeOracle.run A w c) := by
  by_cases feasible : ∃ X, validate A w b c X = true
  · obtain ⟨X,ok⟩ := feasible
    obtain ⟨Y,hit,valid⟩ := minimum_passes ok
    have filtered := selectAvoiding_unchanged_when_allowed A (demands A w) avoid c hit (excluded Y valid)
    simp only [choose,RationalExactEdgeOracle.run,RationalExactEdgeOracle.select,
      filtered,hit,Option.getD_some]
  · push Not at feasible
    simp [accepted,feasible]

theorem prune_overpriced (A : Adjacency n) (w : Weights n) (b : ℕ) (c : Edge n → ℚ≥0)
    (avoid : Finset (Edge n))
    (large : ∀ e ∈ avoid, (b : ℚ≥0) * (∑ f, c f * originalWeight A w f) < c e) :
    accepted A w b c (choose A w avoid c) =
      accepted A w b c (RationalExactEdgeOracle.run A w c) := by
  apply prune
  intro X ok
  have limit := ((validate_iff ..).mp ok).2
  exact Finset.disjoint_left.mpr fun e included omitted =>
    (not_lt_of_ge ((Finset.single_le_sum (fun _ _ => zero_le) included).trans limit)) (large e omitted)

def zeros (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => originalWeight A w e = 0

theorem prune_zeros (A : Adjacency n) (w : Weights n) (b : ℕ) (c : Edge n → ℚ≥0) :
    let prices := penalizedCosts (originalWeight A w) b c
    accepted A w b prices (choose A w (zeros A w) prices) =
      accepted A w b prices (RationalExactEdgeOracle.run A w prices) := by
  apply prune_overpriced
  intro e mem
  have zero := (Finset.mem_filter.mp mem).2
  rw [penalized_potential]
  simp only [penalizedCosts,zero,lt_self_iff_false,ite_false]
  exact lt_add_of_pos_right _ zero_lt_one

end DirectedFlowCutGap.CheckedPricePruning
