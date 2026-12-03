import DirectedFlowCutGap.PotentialBandDraw

/-! A common shift can serve several potentials at once. The short
support is controlled by their combined vertex breakpoints. An arc's
mass is bounded by the sum of its positive increments. -/
namespace DirectedFlowCutGap.MultiplePotentialBands

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (graph)
open PotentialBandCut (band)
variable {n k period : Nat}

def flattened (P : Fin k → Fin n → Nat) (i : Fin (k*n)) : Nat :=
  let p := (finProdFinEquiv : Fin k × Fin n ≃ Fin (k*n)).symm i
  P p.1 p.2

def unionCut (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat) (period shift : Nat) :
    Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin k)).biUnion (fun j => PotentialBandCut.cut A (P j) period shift)

theorem cut_edges (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat) (period shift : Nat) :
    unionCut A P period shift ⊆ graphEdges (graph A) := by
  intro e listed
  obtain ⟨i,_,member⟩ := Finset.mem_biUnion.mp listed
  exact PotentialBandCut.cut_edges A (P i) period shift member

theorem cut_demands (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (shift : Nat) (demands : Set (Fin n × Fin n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) →
      ∃ j, P j s+period ≤ P j t) :
    IsIntegralEdgeCut (graph A) (unionCut A P period shift) demands := by
  intro s t far path
  obtain ⟨j,wide⟩ := separated s t far ⟨path⟩
  let pairs : Set (Fin n × Fin n) := {e | P j e.1+period ≤ P j e.2}
  have cut := PotentialBandCut.cut_demands A (P j) positive shift pairs (fun _ _ h _ => h)
  obtain ⟨e,inPath,chosen⟩ := cut s t wide path
  exact ⟨e,inPath,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,chosen⟩⟩

private theorem flatten_apply (P : Fin k → Fin n → Nat) (j : Fin k) (v : Fin n) :
    flattened P (finProdFinEquiv (j,v)) = P j v := by
  simp [flattened]

private theorem cut_representative (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) {shift : Nat} (within : shift < period) :
    unionCut A P period (PotentialBandCut.representative (flattened P) period shift) =
      unionCut A P period shift := by
  have same (j : Fin k) (v : Fin n) :
      band period (PotentialBandCut.representative (flattened P) period shift) (P j v) =
        band period shift (P j v) := by
    simpa only [flatten_apply] using
      PotentialBandCut.band_representative (flattened P) positive within (finProdFinEquiv (j,v))
  ext e
  simp only [unionCut,Finset.mem_biUnion,PotentialBandCut.cut,Finset.mem_filter,same]

private theorem bucket_count {period a b : Nat} (positive : 0 < period) :
    (PotentialBandCut.shifts period a b).card ≤ b-a := by
  by_cases mono : a ≤ b
  · exact PotentialBandCut.shifts_card positive mono
  · have absent : PotentialBandCut.shifts period a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r inside
      have crossing := (Finset.mem_filter.mp inside).2
      have decrease : band period r b ≤ band period r a :=
        Nat.div_le_div_right (Nat.add_le_add_right (le_of_not_ge mono) r)
      exact (not_lt_of_ge decrease) crossing
    simp [absent]

theorem edge_count (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (u v : Fin n) :
    ((Finset.range period).filter (fun r => (u,v) ∈ unionCut A P period r)).card ≤
      ∑ j : Fin k, (P j v-P j u) := by
  have subset : (Finset.range period).filter (fun r => (u,v) ∈ unionCut A P period r) ⊆
      (Finset.univ : Finset (Fin k)).biUnion (fun j => PotentialBandCut.shifts period (P j u) (P j v)) := by
    intro r selected
    obtain ⟨within,seen⟩ := Finset.mem_filter.mp selected
    obtain ⟨j,_,member⟩ := Finset.mem_biUnion.mp seen
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨within,(Finset.mem_filter.mp member).2.2⟩⟩
  exact (Finset.card_le_card subset).trans ((Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (fun _ _ => bucket_count positive)))

/-- The positive increment allowance bounds the ideal all-cost factor. -/
theorem ideal_factor (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (w : Fin n × Fin n → ℝ≥0) (loss : Nat)
    (cap : ∀ e ∈ graphEdges (graph A),
      ((∑ j : Fin k, (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤ (period : ℝ≥0)*((loss : ℝ≥0)*w e))
    (separated : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) w →
      Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period ≤ P j t) :
    HasEdgeRoundingFactor (graph A) w (loss : ℝ) := by
  classical
  let G := graph A
  let X := unionCut A P period
  refine ⟨Nat.cast_nonneg _,fun price => ?_⟩
  have enough : ∑ shift ∈ Finset.range period, edgeCutCost G price (X shift) ≤
      (period : ℝ≥0)*((loss : ℝ≥0)*weightedEdgeCost G price w) := calc
    _ = ∑ shift ∈ Finset.range period, ∑ e ∈ graphEdges G, if e ∈ X shift then price e else 0 := by
      apply Finset.sum_congr rfl
      intro shift _
      rw [edgeCutCost_eq_sum_of_subset G price (cut_edges A P period shift),← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (cut_edges A P period shift)]
    _ = ∑ e ∈ graphEdges G, (((Finset.range period).filter fun shift => e ∈ X shift).card : ℝ≥0)*price e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ ∑ e ∈ graphEdges G, ((period : ℝ≥0)*((loss : ℝ≥0)*w e))*price e := by
      apply Finset.sum_le_sum
      intro e actual
      have count : (((Finset.range period).filter fun shift => e ∈ X shift).card : ℝ≥0) ≤
          ((∑ j : Fin k, (P j e.2-P j e.1) : Nat) : ℝ≥0) := by
        exact_mod_cast edge_count A P positive e.1 e.2
      exact mul_le_mul_of_nonneg_right (count.trans (cap e actual)) bot_le
    _ = _ := by
      unfold weightedEdgeCost
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
  have selected : ∃ shift ∈ Finset.range period, edgeCutCost G price (X shift) ≤ (loss : ℝ≥0)*weightedEdgeCost G price w := by
    by_contra! expensive
    have nonempty : (Finset.range period).Nonempty := ⟨0,Finset.mem_range.mpr positive⟩
    have tooMuch := Finset.sum_lt_sum_of_nonempty nonempty expensive
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at tooMuch
    exact (not_lt_of_ge enough) tooMuch
  obtain ⟨shift,_,priceBound⟩ := selected
  refine ⟨X shift,cut_edges A P period shift,cut_demands A P positive shift (edgeThresholdDemands G w) separated,?_⟩
  exact_mod_cast priceBound

/-- Averaging over the ideal shifts certifies the all-cost factor one. -/
theorem factor_one (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (w : Fin n × Fin n → ℝ≥0)
    (cap : ∀ e ∈ graphEdges (graph A),
      ((∑ j : Fin k, (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤ (period : ℝ≥0)*w e)
    (separated : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) w →
      Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period ≤ P j t) :
    HasEdgeRoundingFactor (graph A) w 1 := by
  simpa only [Nat.cast_one] using ideal_factor A P positive w 1
    (by simpa only [Nat.cast_one,one_mul] using cap) separated

private theorem event_fiber (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (e : Fin n × Fin n) :
    (∑ r ∈ (PotentialBandCut.breaks (flattened P) period).filter (fun shift => e ∈ unionCut A P period shift),
      PotentialBandCut.frequency (flattened P) period r) =
      ((Finset.range period).filter (fun shift => e ∈ unionCut A P period shift)).card := by
  unfold PotentialBandCut.frequency
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext r
  constructor
  · intro listed
    obtain ⟨within,representative⟩ := Finset.mem_filter.mp listed
    have selected := (Finset.mem_filter.mp representative).2
    rw [cut_representative A P positive (Finset.mem_range.mp within)] at selected
    exact Finset.mem_filter.mpr ⟨within,selected⟩
  · intro listed
    obtain ⟨within,selected⟩ := Finset.mem_filter.mp listed
    refine Finset.mem_filter.mpr ⟨within,Finset.mem_filter.mpr ⟨(PotentialBandCut.representative_spec _ _ _).1,?_⟩⟩
    rw [cut_representative A P positive (Finset.mem_range.mp within)]
    exact selected

def family (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat) (period : Nat) :
    List (Finset (Fin n × Fin n)) :=
  (FloorFrequencyFamily.family (PotentialBandCut.breaks (flattened P) period) period
    (PotentialBandCut.gapFrequency (flattened P) period)).map (unionCut A P period)

private theorem gap_total (P : Fin k → Fin n → Nat) (positive : 0 < period) :
    (∑ r ∈ PotentialBandCut.breaks (flattened P) period, PotentialBandCut.gapFrequency (flattened P) period r) =
      period := by
  calc
    _ = ∑ r ∈ PotentialBandCut.breaks (flattened P) period, PotentialBandCut.frequency (flattened P) period r :=
      Finset.sum_congr rfl (fun _ listed => PotentialBandCut.gap_frequency_eq positive listed)
    _ = _ := PotentialBandCut.frequency_total (flattened P) period

theorem horizon (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat) (positive : 0 < period) :
    0 < (family A P period).length ∧ (family A P period).length ≤ 2*(k*n+1) := by
  have floor := FloorFrequencyFamily.horizon (PotentialBandCut.breaks (flattened P) period)
    (PotentialBandCut.gapFrequency (flattened P) period) positive (gap_total P positive)
  have nonempty : 0 < (PotentialBandCut.breaks (flattened P) period).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_insert_self ..⟩
  have count := PotentialBandCut.breaks_card (flattened P) period
  simpa only [family,List.length_map] using
    And.intro (nonempty.trans_le floor.1) (floor.2.trans (Nat.mul_le_mul_left 2 count))

theorem family_cuts (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (demands : Set (Fin n × Fin n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) →
      ∃ j, P j s+period ≤ P j t) :
    ∀ X ∈ family A P period, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X demands := by
  intro X listed
  obtain ⟨shift,_,rfl⟩ := List.mem_map.mp listed
  exact ⟨cut_edges A P period shift,cut_demands A P positive shift demands separated⟩

theorem family_marginal (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (positive : 0 < period) (u v : Fin n) (allowance : ℝ≥0)
    (fits : ((∑ j : Fin k, (P j v-P j u) : Nat) : ℝ≥0) ≤ period*allowance) :
    ((family A P period).countP (fun X => decide ((u,v) ∈ X)) : ℝ≥0) ≤
      2*((family A P period).length : ℝ≥0)*allowance := by
  let B := PotentialBandCut.breaks (flattened P) period
  let mass := PotentialBandCut.gapFrequency (flattened P) period
  have floor := FloorFrequencyFamily.event_bound B mass positive (gap_total P positive)
    (fun r => decide ((u,v) ∈ unionCut A P period r))
  simp only [decide_eq_true_eq] at floor
  have event : (∑ r ∈ Finset.filter (fun x => (u,v) ∈ unionCut A P period x) B, mass r) =
      ((Finset.range period).filter (fun r => (u,v) ∈ unionCut A P period r)).card := by
    refine (Finset.sum_congr rfl (fun _ listed => PotentialBandCut.gap_frequency_eq positive
      (Finset.mem_filter.mp listed).1)).trans (event_fiber A P positive (u,v))
  rw [event] at floor
  have cap : period*(family A P period).countP (fun X => decide ((u,v) ∈ X)) ≤
       2*(family A P period).length*(∑ j : Fin k, (P j v-P j u)) := by
    unfold family
    simp only [List.countP_map,Function.comp_def,List.length_map]
    exact floor.trans (Nat.mul_le_mul_left _ (edge_count A P positive u v))
  have capped : (period : ℝ≥0)*(family A P period).countP (fun X => decide ((u,v) ∈ X)) ≤
      2*((family A P period).length : ℝ≥0)*((∑ j : Fin k, (P j v-P j u) : Nat) : ℝ≥0) := by
    exact_mod_cast cap
  have posNN : (0 : ℝ≥0) < period := by exact_mod_cast positive
  apply (mul_le_mul_iff_right₀ posNN).mp
  refine capped.trans ((mul_le_mul_of_nonneg_left fits (by positivity)).trans_eq ?_)
  ring

end DirectedFlowCutGap.MultiplePotentialBands
