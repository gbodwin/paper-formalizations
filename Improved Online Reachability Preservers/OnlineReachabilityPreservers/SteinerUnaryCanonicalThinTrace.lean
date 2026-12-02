import OnlineReachabilityPreservers.SteinerUnaryThinCacheSamplesMachine
import OnlineReachabilityPreservers.SteinerUnaryThinTraceMachine

/-! Identify the exact prepared thin trace for a canonical graph and decoded samples. -/

namespace OnlineReachabilityPreservers

open Turing

/-- The table has a cell for every ordered pair and enough bits for every load. -/
def steinerUnaryCanonicalThinCells (n m : ℕ) : List (List Bool) :=
  List.replicate (n*n) (List.replicate (m+1) false)

theorem steinerUnaryCanonicalThinCells_encodes (n m : ℕ) :
    EncodesThinLoadTable (emptyFinThinLoads n) (steinerUnaryCanonicalThinCells n m) (m+1) := by
  have zeroWidth (w : ℕ) : binaryWordValue (List.replicate w false)=0 := by
    induction w with
    | zero => rfl
    | succ w ih =>
      change 0+2*binaryWordValue (List.replicate w false)=0
      rw [ih]
  constructor
  · simp [steinerUnaryCanonicalThinCells,emptyFinThinLoads,zeroWidth]
  · intro cell present
    simp only [steinerUnaryCanonicalThinCells,List.mem_replicate] at present
    rw [present.2,List.length_replicate]

private def steinerUnaryCanonicalThinFactor (n : ℕ) : List Bool :=
  (thinRoundingFactor n (steinerThinThreshold n)).bits

/-- Canonical graph rows describe the supply arcs, while all pairs index the zero table. -/
noncomputable def encodeSteinerUnaryCanonicalThinTrace {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) (demands : List (Fin n × Fin n)) : List SteinerThinTraceSymbol :=
  encodeSteinerUnaryThinTrace (steinerPresentArcQueries G) (steinerAllArcQueries n)
    (steinerUnaryCanonicalThinCells n G.card) G.card.bits (steinerUnaryCanonicalThinFactor n)
    (steinerUnaryThinCacheCanonicalSamples G records) demands G.card

/-- The final load table of the exact prepared trace is the Section 5 fractional state. -/
theorem steinerUnaryCanonicalThinTrace_loads_factorBits {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) (factorBits : List Bool) (demands : List (Fin n × Fin n))
    (feasible : ∀ demand ∈ demands, Reach G demand.1 demand.2) :
    let final := steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factorBits (steinerUnaryThinCacheCanonicalSamples G records)
      G.card demands (steinerUnaryCanonicalThinCells n G.card)
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending final.2 (G.card+1) ∧
      ending.read = thinCoverRun G demands ∧ ∀ e ∈ G, ending.read e≤G.card.log2+1 := by
  let arcs := steinerPresentArcQueries G
  let keys := steinerAllArcQueries n
  let code (v : Fin n) := v.val.bits
  let cells := steinerUnaryCanonicalThinCells n G.card
  have graph : arcs.toFinset=G := by
    ext e
    rw [List.mem_toFinset,steinerPresentArcQueries_mem]
  have all (e : Fin n × Fin n) : e ∈ keys := steinerAllArcQueries_cover e
  have size : ∀ v : Fin n, (code v).length≤n := by
    intro v
    change v.val.bits.length≤n
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans v.isLt.le
  have width : arcs.toFinset.card.log2+1 < 2^(G.card+1) := by
    rw [graph]
    exact (Nat.succ_le_succ (Nat.log2_le_self _)).trans_lt Nat.lt_two_pow_self
  have refines := steinerThinNativeTraceFrom_refines arcs keys demands
    (steinerPresentArcQueries_nodup G) all (by simpa only [graph] using feasible)
    code (fun v => steinerUnaryBinaryWord_value v.val) size n.bits G.card.bits factorBits
    (steinerUnaryBinaryWord_value n) (by rw [graph,steinerUnaryBinaryWord_value]) width
    (steinerUnaryThinCacheCanonicalSamples G records) (emptyFinThinLoads n) cells
    (steinerUnaryCanonicalThinCells_encodes n G.card) (fun e _ => by rw [emptyFinThinLoads_read]; exact Nat.zero_le _)
  have initial : (emptyFinThinLoads n).read = fun _ => 0 := funext emptyFinThinLoads_read
  simpa only [graph,initial,thinCoverRun] using refines

/-- Specialize the load table to the rounding factor of the Section 5 controller. -/
theorem steinerUnaryCanonicalThinTrace_loads {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) (demands : List (Fin n × Fin n))
    (feasible : ∀ demand ∈ demands, Reach G demand.1 demand.2) :
    let final := steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits (steinerUnaryCanonicalThinFactor n) (steinerUnaryThinCacheCanonicalSamples G records)
      G.card demands (steinerUnaryCanonicalThinCells n G.card)
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending final.2 (G.card+1) ∧
      ending.read = thinCoverRun G demands ∧ ∀ e ∈ G, ending.read e≤G.card.log2+1 :=
  steinerUnaryCanonicalThinTrace_loads_factorBits G records (steinerUnaryCanonicalThinFactor n) demands feasible

/-- The native rounding keys and bits select exactly the edges from the decoded thin seed. -/
theorem steinerUnaryCanonicalThinRounded_edges_factor {n width : ℕ} (G : Arcs (Fin n))
    (factor : ℕ) (sample : ThinSample G) (rejections : G → ℕ) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width) :
    let records := fun i => (sample ((steinerArcIndex G).symm i),rejections ((steinerArcIndex G).symm i))
    (steinerThinRoundedSampleArcs (steinerUnaryThinCacheCanonicalSamples G records)
      factor.bits cells).toFinset =
      roundedThinArcs G factor table.read sample := by
  intro records
  let samples := steinerUnaryThinCacheCanonicalSamples G records
  have keys : (samples.map BinaryThinThresholdRow.reference).toFinset =
      (prepareThinThresholdRowsWithSeedReads G G.card sample).1 := by
    dsimp only [samples]
    rw [steinerUnaryThinCacheCanonicalSamples_reference]
    simpa only [records,steinerCanonicalArcSeedRows_ofFn,List.map_ofFn,Function.comp_def] using
      steinerCanonicalArcSeedRows_thresholdSet G sample rejections
  have round := (prepareThinThresholdRowsWithSeedReads_spec G G.card rfl sample).2 factor table.read
  change (steinerThinRoundedSampleArcs samples factor.bits cells).toFinset = _
  rw [← round,← keys,steinerThinRoundedSampleArcs_value samples factor.bits cells table encoded,
    steinerUnaryBinaryWord_value]
  ext arc
  simp only [roundedFromThinThresholdRows,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,List.mem_map,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨row,⟨present,fits⟩,same⟩
    exact ⟨row.reference,⟨⟨row,present,rfl⟩,fits⟩,same⟩
  · rintro ⟨_,⟨⟨row,present,rfl⟩,fits⟩,same⟩
    exact ⟨row,⟨present,fits⟩,same⟩

/-- Specialize the rounded arcs to the factor used in Section 5. -/
theorem steinerUnaryCanonicalThinRounded_edges {n width : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width) :
    let records := fun i => (sample ((steinerArcIndex G).symm i),rejections ((steinerArcIndex G).symm i))
    (steinerThinRoundedSampleArcs (steinerUnaryThinCacheCanonicalSamples G records)
      (steinerUnaryCanonicalThinFactor n) cells).toFinset =
      roundedThinArcs G (thinRoundingFactor n (steinerThinThreshold n)) table.read sample :=
  steinerUnaryCanonicalThinRounded_edges_factor G (thinRoundingFactor n (steinerThinThreshold n)) sample rejections table cells encoded

/-- The returned miss flag has the same meaning as reachability in the exact rounded graph. -/
theorem steinerUnaryCanonicalThinRounded_miss_factor {n width : ℕ} (G : Arcs (Fin n))
    (factor : ℕ) (sample : ThinSample G) (rejections : G → ℕ) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width) (source target : Fin n) :
    let records := fun i => (sample ((steinerArcIndex G).symm i),rejections ((steinerArcIndex G).symm i))
    steinerThinRoundedServiceFlag (steinerUnaryThinCacheCanonicalSamples G records)
      factor.bits cells source target =
      decide (source ∉ reaches (roundedThinArcs G factor table.read sample) target) := by
  intro records
  rw [steinerThinRoundedServiceFlag_value,steinerUnaryCanonicalThinRounded_edges_factor G factor sample rejections table cells encoded]

/-- Specialize the meaning of the miss bit to the factor used in Section 5. -/
theorem steinerUnaryCanonicalThinRounded_miss {n width : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width) (source target : Fin n) :
    let records := fun i => (sample ((steinerArcIndex G).symm i),rejections ((steinerArcIndex G).symm i))
    steinerThinRoundedServiceFlag (steinerUnaryThinCacheCanonicalSamples G records)
      (steinerUnaryCanonicalThinFactor n) cells source target =
      decide (source ∉ reaches (roundedThinArcs G (thinRoundingFactor n (steinerThinThreshold n)) table.read sample) target) :=
  steinerUnaryCanonicalThinRounded_miss_factor G (thinRoundingFactor n (steinerThinThreshold n)) sample rejections table cells encoded source target

end OnlineReachabilityPreservers
