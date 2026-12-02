import OnlineReachabilityPreservers.SteinerUnaryThinServiceSimpleGraphs

/-! Charge the native simple-route run using the original graph, cutoff and arrival lengths. -/

namespace OnlineReachabilityPreservers

/-- Each re-encoded threshold is bounded by its original rank times the native rounding factor. -/
theorem steinerUnaryThinServiceSimpleThresholdWord_length_le {n : ℕ} (G : Arcs (Fin n))
    (cutoff : ℕ) (sample : ThinSample G) :
    (encodeSteinerUnaryThinRoundingSampleStream (steinerUnaryThinServiceSimpleThresholdRows G cutoff sample)).length≤
      G.card*(2*n+(5*n+4)*G.card+1) := by
  let samples := steinerUnaryThinServiceSimpleThresholdRows G cutoff sample
  let original := thinRoundingFactor n (min n cutoff)
  let native := thinRoundingFactor n n
  have count : samples.length=G.card := by
    simp only [samples,steinerUnaryThinServiceSimpleThresholdRows,steinerThinRescaleThresholdRows,
      List.length_map,steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples,List.length_ofFn]
  have factorBound : native≤5*n+4 := by
    have log := Nat.log2_le_self n
    change n+4*(n.log2+1)≤_
    omega
  have sizeBits (x : ℕ) : x.bits.length≤x := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have field (row : BinaryThinThresholdRow n) (present : row∈samples) :
      row.sample.length≤(5*n+4)*G.card := by
    simp only [samples,steinerUnaryThinServiceSimpleThresholdRows,steinerThinRescaleThresholdRows] at present
    obtain ⟨previous,inOriginal,rfl⟩ := List.mem_map.mp present
    simp only [steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples] at inOriginal
    obtain ⟨coordinate,rfl⟩ := List.mem_ofFn.mp inOriginal
    let rank := sample ((steinerArcIndex G).symm coordinate)
    change ((native*binaryWordValue rank.val.bits/original).bits).length≤_
    rw [steinerUnaryBinaryWord_value]
    exact (sizeBits _).trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul factorBound rank.isLt.le))
  have packed := encodeSteinerUnaryThinRoundingSampleStream_length_le samples ((5*n+4)*G.card) field
  simpa only [count,Nat.add_assoc] using packed

/-- The original graph, unary dimension, cutoff word and chronological queue determine the input size. -/
def steinerUnaryThinServiceSimpleSourceLength {n : ℕ} (graph requests : List (Fin n × Fin n)) (cutoffBits : List Bool) : ℕ :=
  (steinerUnaryOriginalLateGraph graph).length+n+cutoffBits.length+(steinerUnaryThinChronologicalQueue requests).length

/-- The native admission word and re-encoded samples have a cubic size bound. -/
noncomputable def steinerUnaryThinServiceSimpleFrameBound : Polynomial ℕ :=
  let x := Polynomial.X
  5*x^3+6*x^2+3*x

theorem steinerUnaryThinServiceSimpleFrameLength_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (sample : ThinSample graph.toFinset) :
    steinerUnaryThinServiceReplayInputLength graph requests n.bits
      (steinerUnaryThinServiceSimpleThresholdRows graph.toFinset (binaryWordValue cutoffBits) sample)≤
      steinerUnaryThinServiceSimpleFrameBound.eval (steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits) := by
  let size := steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits
  let raw := steinerUnaryOriginalLateGraph graph
  let stream := steinerUnaryThinChronologicalQueue requests
  let m := graph.toFinset.card
  let samples := steinerUnaryThinServiceSimpleThresholdRows graph.toFinset (binaryWordValue cutoffBits) sample
  have fields : raw.length+n+stream.length≤size := by
    dsimp only [raw,stream,size,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have nLe : n≤size := by omega
  have rawLe : raw.length≤size := by omega
  have mLe : m≤size :=
    ((List.toFinset_card_le graph).trans (steinerUnaryThinServiceRawGraphCount_le graph)).trans rawLe
  have nBits : n.bits.length≤n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have sampleBound :=
    steinerUnaryThinServiceSimpleThresholdWord_length_le graph.toFinset (binaryWordValue cutoffBits) sample
  change (encodeSteinerUnaryThinRoundingSampleStream samples).length≤m*(2*n+(5*n+4)*m+1) at sampleBound
  have enlarged : m*(2*n+(5*n+4)*m+1)≤5*size^3+6*size^2+size := by
    calc
      _ ≤ size*(2*size+(5*size+4)*size+1) := by gcongr
      _ = _ := by ring
  simp only [steinerUnaryThinServiceSimpleFrameBound,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change raw.length+n.bits.length+n+stream.length+(encodeSteinerUnaryThinRoundingSampleStream samples).length≤
    5*size^3+6*size^2+3*size
  omega

/-- A polynomial in the original tape lengths covers the native execution on the re-encoded input. -/
noncomputable def steinerUnaryThinServiceSimpleSourceClock : Polynomial ℕ :=
  steinerUnaryThinServiceSelectionClock.comp steinerUnaryThinServiceSimpleFrameBound

theorem steinerUnaryThinServiceSimpleClock_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (sample : ThinSample graph.toFinset) :
    steinerUnaryThinServiceSelectionClock.eval (steinerUnaryThinServiceReplayInputLength graph requests n.bits
      (steinerUnaryThinServiceSimpleThresholdRows graph.toFinset (binaryWordValue cutoffBits) sample))≤
      steinerUnaryThinServiceSimpleSourceClock.eval (steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits) := by
  have increases (p : Polynomial ℕ) : Monotone p.eval := by
    intro x y order
    change p.eval x≤p.eval y
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))
  simp only [steinerUnaryThinServiceSimpleSourceClock,Polynomial.eval_comp]
  exact increases steinerUnaryThinServiceSelectionClock
    (steinerUnaryThinServiceSimpleFrameLength_le graph requests cutoffBits sample)

end OnlineReachabilityPreservers
