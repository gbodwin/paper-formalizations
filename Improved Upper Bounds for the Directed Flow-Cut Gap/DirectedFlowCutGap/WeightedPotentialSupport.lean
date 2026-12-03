import DirectedFlowCutGap.CertifiedConservativePotential

/-! Store the exact shifted law by intervals. The number of rows is
independent of the period and the different rows may have unequal mass. -/
namespace DirectedFlowCutGap.PotentialBandCut

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)

variable {n period : Nat}

def weightedRows (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (period : Nat) :
    List (Finset (Fin n × Fin n) × Nat) :=
  ((breaks potential period).sort (· ≤ ·)).map fun k =>
    (cut A potential period k,gapFrequency potential period k)

private theorem sort_sum (S : Finset Nat) (f : Nat → Nat) :
    ((S.sort (· ≤ ·)).map f).sum = ∑ a ∈ S, f a := by
  rw [← List.sum_toFinset _ (Finset.sort_nodup S (· ≤ ·))]
  simp

theorem rows_total (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    ((weightedRows A potential period).map Prod.snd).sum = period := by
  rw [weightedRows,List.map_map,sort_sum]
  simpa only [Function.comp_def] using
    (Finset.sum_congr rfl (fun _ listed => gap_frequency_eq positive listed)).trans
      (frequency_total potential period)

theorem rows_event_count (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (event : Finset (Fin n × Fin n) → Prop) [DecidablePred event] :
    ((weightedRows A potential period).map (fun (X,count) => if event X then count else 0)).sum =
      ((Finset.range period).filter (fun k => event (cut A potential period k))).card := by
  rw [weightedRows,List.map_map,sort_sum]
  simp only [Function.comp_def]
  rw [← Finset.sum_filter]
  have sums : (∑ a ∈ (breaks potential period).filter (fun k => event (cut A potential period k)),
      gapFrequency potential period a) =
      ∑ a ∈ (breaks potential period).filter (fun k => event (cut A potential period k)),
        frequency potential period a :=
    Finset.sum_congr rfl (fun _ listed => gap_frequency_eq positive (Finset.mem_filter.mp listed).1)
  rw [sums]
  unfold frequency
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext k
  constructor
  · intro accepted
    obtain ⟨within,selected⟩ := Finset.mem_filter.mp accepted
    have hit := (Finset.mem_filter.mp selected).2
    rw [cut_representative A potential positive (Finset.mem_range.mp within)] at hit
    exact Finset.mem_filter.mpr ⟨within,hit⟩
  · intro accepted
    obtain ⟨within,hit⟩ := Finset.mem_filter.mp accepted
    refine Finset.mem_filter.mpr ⟨within,Finset.mem_filter.mpr ⟨(representative_spec _ _ _).1,?_⟩⟩
    rw [cut_representative A potential positive (Finset.mem_range.mp within)]
    exact hit

theorem rows_mass (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period)
    (u v : Fin n) (mono : potential u ≤ potential v) :
    ((weightedRows A potential period).map
      (fun (X,count) => if (u,v) ∈ X then count else 0)).sum ≤ potential v-potential u := by
  rw [rows_event_count A potential positive (fun X => (u,v) ∈ X)]
  exact edge_count A potential positive u v mono

theorem rows_spec {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    (certified : valid A w potential period = true) :
    let rows := weightedRows A potential period
    rows.length ≤ n+1 ∧ (rows.map Prod.snd).sum = period ∧
    (∀ r ∈ rows, 0 < r.2 ∧ r.1 ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) r.1 (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e ∈ graphEdges (graph A),
      (((rows.map (fun (X,count) => if e ∈ X then count else 0)).sum : Nat) : ℝ≥0) ≤
        (period : ℝ≥0)*weights w e := by
  dsimp only
  obtain ⟨positive,mono,lengths⟩ := valid_spec certified
  refine ⟨by simpa only [weightedRows,List.length_map,Finset.length_sort] using breaks_card potential period,
    rows_total A potential positive,?_,?_⟩
  · intro r listed
    obtain ⟨l,inSort,rfl⟩ := List.mem_map.mp listed
    have inBreaks := (Finset.mem_sort (· ≤ ·)).mp inSort
    have next := nextBreak_spec (potential := potential) (break_lt positive inBreaks)
    refine ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp next.1).2,cut_edges A potential period l,?_⟩
    exact cut_demands A potential positive l _ fun s t demand reached =>
      (threshold_pair_iff A potential positive (weights w) mono lengths reached).mp demand
  · rintro ⟨u,v⟩ present
    rw [lengths _ present]
    exact_mod_cast rows_mass A potential positive u v (mono (u,v) present)

end DirectedFlowCutGap.PotentialBandCut
