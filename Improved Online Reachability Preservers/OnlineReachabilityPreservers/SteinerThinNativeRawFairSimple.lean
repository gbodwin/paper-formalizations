import OnlineReachabilityPreservers.SteinerUnaryThinFairSimpleSelection

/-! Connect the native original-input execution to the simple-route guarantee in Theorem 19. -/

namespace OnlineReachabilityPreservers

open Finset StateTransition Turing
open scoped BigOperators

private abbrev NativeRawFairSimpleHost := steinerUnaryThinFairSimpleSelectionMachine
private abbrev NativeRawFairSimpleBits {n : ℕ} (G : Arcs (Fin n)) :=
  G → Fin (thinModuloWidth G.card) → Bool

/-- At positive cutoff, the explicit expected-size coefficient is at most
sixteen times the cutoff times the square of the logarithmic vertex bound. -/
theorem thinRoundingFactor_logsq_le {n m cutoff : ℕ} (arcs : m≤n^2) (positive : 0<cutoff) :
    thinRoundingFactor n (min n cutoff)*(m.log2+2)+1≤16*cutoff*(n.log2+1)^2 := by
  let logBound := n.log2+1
  have logPositive : 1≤logBound := by dsimp only [logBound]; omega
  have arcLog : m.log2+2≤3*logBound := by
    by_cases empty : m=0
    · subst m
      simp only [Nat.log2_zero]
      omega
    have before : m<2^(2*logBound) := by
      calc
        m ≤ n^2 := arcs
        _ < (2^logBound)^2 := Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
        _ = 2^(2*logBound) := by rw [← pow_mul,Nat.mul_comm logBound]
    have log := (Nat.log2_lt empty).mpr before
    omega
  have cutoffTimes : cutoff≤cutoff*logBound := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left cutoff logPositive
  have logTimes : logBound≤cutoff*logBound := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right logBound (show 1≤cutoff by omega)
  have factor : thinRoundingFactor n (min n cutoff)≤5*(cutoff*logBound) := by
    change min n cutoff+4*logBound≤5*(cutoff*logBound)
    exact (Nat.add_le_add (Nat.min_le_right _ _) le_rfl).trans (by omega)
  have one : 1≤cutoff*logBound^2 := by
    have square := Nat.pow_le_pow_left logPositive 2
    exact Nat.mul_le_mul (show 1≤cutoff by omega) square
  calc
    _ ≤ (5*(cutoff*logBound))*(3*logBound)+1 := Nat.add_le_add_right (Nat.mul_le_mul factor arcLog) 1
    _ ≤ (5*(cutoff*logBound))*(3*logBound)+cutoff*logBound^2 := Nat.add_le_add_left one _
    _ = _ := by ring

/-- One polynomial in the original input lengths bounds the complete native simple-route run. -/
noncomputable def steinerUnaryThinFairSimpleSelectionClock : Polynomial ℕ :=
  steinerUnaryThinFairThresholdsClock+steinerUnaryThinServiceSimpleSourceClock+2

/-- The original-input run returns the exact selected graph on every supplied prefix. -/
theorem steinerUnaryThinFairSimpleSelectionMachine_outputs {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (bits : NativeRawFairSimpleBits graph.toFinset) (suffix : List Bool) :
    let G := graph.toFinset
    let initial := steinerUnaryThinFairSimpleSelectionStart (steinerUnaryOriginalLateGraph graph) cutoffBits n
      (steinerUnaryThinChronologicalQueue requests) (steinerThinCanonicalSeedBitStream G bits++suffix)
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits
    let selected := steinerUnaryThinServiceSimpleFairRows G (binaryWordValue cutoffBits) bits requests
    ∃ final : NativeRawFairSimpleHost.Cfg,
      Nonempty (EvalsToInTime NativeRawFairSimpleHost.step initial (some final)
        (steinerUnaryThinFairSimpleSelectionClock.eval X)) ∧
      final.stk NativeRawFairSimpleHost.k₁ =
        (encodeSteinerUnaryCutRowStream selected).map (fun word => Sum.inl (Sum.inr (Sum.inl word))) := by
  intro G initial X selected
  have run := steinerUnaryThinFairSimpleSelectionMachine_sampled graph requests cutoffBits bits suffix
  dsimp only at run
  simp only [steinerUnaryThinFairSimpleSelectionClock,Polynomial.eval_add,Polynomial.eval_ofNat]
  exact ⟨_,⟨run⟩,steinerUnaryThinFairSimpleSelectionHalted_output _ _ _ _⟩

/-- On a fixed simple-route-thin trace, one fair array suffices for all feasible prefixes.
It starts with the raw graph, unary vertex count, binary cutoff, chronological requests and fair bits. -/
theorem theorem19_thin_native_raw_fair_simple_routes {n : ℕ} (graph : List (Fin n × Fin n)) (Z : Arcs (Fin n))
    (sub : Z⊆graph.toFinset) (cutoffBits : List Bool) (requests : List (Fin n × Fin n))
    (thin : ∀ d∈requests, d.1≠d.2 → (simpleRouteVertices graph.toFinset d).card≤binaryWordValue cutoffBits)
    (feasible : ∀ d∈requests, Reach Z d.1 d.2) :
    let G := graph.toFinset
    let cutoff := binaryWordValue cutoffBits
    let factor := thinRoundingFactor n (min n cutoff)
    let target := Real.exp 1*((factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    let rows := steinerUnaryThinServiceSimpleFairRows G cutoff
    let output (bits : NativeRawFairSimpleBits G) (D : List (Fin n × Fin n)) := (rows bits D).toFinset
    (∀ bits : NativeRawFairSimpleBits G, (steinerThinCanonicalSeedBitStream G bits).length≤2*G.card^2) ∧
    (∀ bits D, D<+:requests →
      let initial := steinerUnaryThinFairSimpleSelectionStart (steinerUnaryOriginalLateGraph graph) cutoffBits n
        (steinerUnaryThinChronologicalQueue D) (steinerThinCanonicalSeedBitStream G bits)
      let X := steinerUnaryThinServiceSimpleSourceLength graph D cutoffBits
      ∃ final : NativeRawFairSimpleHost.Cfg,
        Nonempty (EvalsToInTime NativeRawFairSimpleHost.step initial (some final)
          (steinerUnaryThinFairSimpleSelectionClock.eval X)) ∧
        final.stk NativeRawFairSimpleHost.k₁ =
          (encodeSteinerUnaryCutRowStream (rows bits D)).map (fun word => Sum.inl (Sum.inr (Sum.inl word)))) ∧
    (∀ bits D, D<+:requests → output bits D⊆G ∧ Preserves G (output bits D) D) ∧
    (∀ bits D E, D<+:E → E<+:requests → output bits D⊆output bits E) ∧
    (∑ bits : NativeRawFairSimpleBits G, ((output bits requests).card:ℝ))/(Fintype.card (NativeRawFairSimpleBits G):ℝ)≤
      Real.exp 1*(((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card) ∧
    finiteProbability (univ.filter fun bits => target<(output bits requests).card)≤Real.exp 1*(2/(n:ℝ)^2) := by
  classical
  intro G cutoff factor target rows output
  obtain ⟨budget,valid,grows,mean,tail⟩ :=
    theorem19_thin_native_simple_routes_fair_bits G Z sub cutoff requests thin feasible
  refine ⟨?_,?_,valid,grows,mean,tail⟩
  · intro bits
    rw [steinerThinCanonicalSeedBitStream_length]
    exact budget
  · intro bits D _
    simpa only [List.append_nil] using steinerUnaryThinFairSimpleSelectionMachine_outputs graph D cutoffBits bits []

/-- The explicit bound realizes the paper's polylogarithmic competitive rate, including cutoff zero. -/
theorem theorem19_thin_native_raw_fair_expected_logsq {n : ℕ} (graph : List (Fin n × Fin n)) (Z : Arcs (Fin n))
    (sub : Z⊆graph.toFinset) (cutoffBits : List Bool) (requests : List (Fin n × Fin n))
    (thin : ∀ d∈requests, d.1≠d.2 → (simpleRouteVertices graph.toFinset d).card≤binaryWordValue cutoffBits)
    (feasible : ∀ d∈requests, Reach Z d.1 d.2) :
    let G := graph.toFinset
    let cutoff := binaryWordValue cutoffBits
    let output (bits : NativeRawFairSimpleBits G) := (steinerUnaryThinServiceSimpleFairRows G cutoff bits requests).toFinset
    (∑ bits : NativeRawFairSimpleBits G, ((output bits).card:ℝ))/(Fintype.card (NativeRawFairSimpleBits G):ℝ)≤
      16*Real.exp 1*(cutoff:ℝ)*((n.log2:ℝ)+1)^2*Z.card := by
  classical
  intro G cutoff output
  by_cases zero : cutoff=0
  · have onlySelf : distinctNonselfTrace requests=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d present
      obtain ⟨arrived,different⟩ := mem_distinctNonselfTrace.mp present
      have within : (simpleRouteVertices G d).card≤cutoff := thin d arrived different
      have ends := simpleRouteVertices_endpoints (reach_mono sub (feasible d arrived))
      have positive : 0<(simpleRouteVertices G d).card := card_pos.mpr ⟨d.1,ends.1⟩
      omega
    have empty (bits : NativeRawFairSimpleBits G) : output bits=∅ := by
      unfold output steinerUnaryThinServiceSimpleFairRows steinerUnaryThinServiceSimpleRows
      rw [onlySelf]
      rfl
    simp only [empty,card_empty,Nat.cast_zero,sum_const_zero,zero_div,zero,mul_zero,zero_mul]
    exact le_rfl
  have cap : G.card≤n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using card_le_univ G
  have positive : 0<cutoff := Nat.pos_of_ne_zero zero
  have size := thinRoundingFactor_logsq_le cap positive
  have coefficient : ((thinRoundingFactor n (min n cutoff):ℝ)*((G.card.log2:ℝ)+2)+1)≤
      16*(cutoff:ℝ)*((n.log2:ℝ)+1)^2 := by exact_mod_cast size
  obtain ⟨_,_,_,_,mean,_⟩ := theorem19_thin_native_raw_fair_simple_routes graph Z sub cutoffBits requests thin feasible
  calc
    _ ≤ Real.exp 1*(((thinRoundingFactor n (min n cutoff):ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card) := mean
    _ ≤ Real.exp 1*((16*(cutoff:ℝ)*((n.log2:ℝ)+1)^2)*Z.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by ring

end OnlineReachabilityPreservers
