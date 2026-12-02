import OnlineReachabilityPreservers.SteinerThinNativeSimpleFairBits
import OnlineReachabilityPreservers.SteinerUnaryThinFairSelection
import OnlineReachabilityPreservers.SteinerUnaryThinServiceSimpleClock

/-! The original-input native interval selector's fair-bit guarantees and polynomial clock. -/

namespace OnlineReachabilityPreservers

open Finset StateTransition Turing
open scoped BigOperators

private abbrev NativeFairIntervalBits {n : ℕ} (G : Arcs (Fin n)) :=
  G → Fin (thinModuloWidth G.card) → Bool

private abbrev NativeFairIntervalHost := steinerUnaryThinFairSelectionMachine

/-- The graph selected by the original-input run on a fixed array of fair bits. -/
def steinerUnaryThinServiceFairIntervalRows {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ)
    (bits : NativeFairIntervalBits G) (arrivals : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  steinerUnaryThinServiceOriginalRows G cutoff (thinThresholdsFromFairBits G bits) arrivals

/-- The original raw graph, unary dimension, cutoff and chronological queue determine the clock. -/
noncomputable def steinerUnaryThinFairSelectionClock : Polynomial ℕ :=
  let X := Polynomial.X
  steinerUnaryThinCanonicalSeedPacketsClock +
    steinerUnaryThinServiceSelectionClock.comp (3*X^2+2*X) + 2

private theorem thinFairIntervalSampleWord_length {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G) :
    (encodeSteinerUnaryThinRoundingSampleStream (steinerUnaryThinServiceThresholdRows G sample)).length≤
      G.card*(2*n+G.card+1) := by
  let rows := steinerUnaryThinServiceThresholdRows G sample
  have count : rows.length=G.card := by
    simp only [rows,steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples,List.length_ofFn]
  have bounded (row : BinaryThinThresholdRow n) (present : row ∈ rows) : row.sample.length≤G.card := by
    simp only [rows,steinerUnaryThinServiceThresholdRows,steinerUnaryThinCacheCanonicalSamples] at present
    obtain ⟨index,rfl⟩ := List.mem_ofFn.mp present
    let rank := sample ((steinerArcIndex G).symm index)
    change rank.val.bits.length≤G.card
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans rank.isLt.le
  have bound := encodeSteinerUnaryThinRoundingSampleStream_length_le rows G.card bounded
  simpa only [count,Nat.add_assoc] using bound

private theorem thinFairIntervalFrameLength {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (sample : ThinSample graph.toFinset) :
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits
    steinerUnaryThinServiceReplayInputLength graph requests cutoffBits
      (steinerUnaryThinServiceThresholdRows graph.toFinset sample)≤3*X^2+2*X := by
  intro X
  let G := graph.toFinset
  let m := G.card
  have nLe : n≤X := by
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have mLe : m≤X := by
    have before : m≤(steinerUnaryOriginalLateGraph graph).length :=
      (List.toFinset_card_le graph).trans (steinerUnaryThinServiceRawGraphCount_le graph)
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have word := thinFairIntervalSampleWord_length G sample
  have core : X+(encodeSteinerUnaryThinRoundingSampleStream (steinerUnaryThinServiceThresholdRows G sample)).length =
      steinerUnaryThinServiceReplayInputLength graph requests cutoffBits (steinerUnaryThinServiceThresholdRows G sample) := by
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength,steinerUnaryThinServiceReplayInputLength]
    omega
  rw [← core]
  calc
    _ ≤ X+m*(2*n+m+1) := Nat.add_le_add_left word _
    _ ≤ X+X*(2*X+X+1) :=
      Nat.add_le_add_left (Nat.mul_le_mul mLe (by omega)) _
    _ = _ := by ring

/-- The complete run clock is bounded by a polynomial in the original input lengths. -/
theorem steinerUnaryThinFairSelectionClock_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (sample : ThinSample graph.toFinset) :
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits
    steinerUnaryThinCanonicalSeedPacketsClock.eval (steinerUnaryOriginalLateGraph graph).length +
      steinerUnaryThinServiceSelectionClock.eval (steinerUnaryThinServiceReplayInputLength graph requests cutoffBits
        (steinerUnaryThinServiceThresholdRows graph.toFinset sample))+2≤steinerUnaryThinFairSelectionClock.eval X := by
  intro X
  have increases (p : Polynomial ℕ) : Monotone p.eval := by
    intro x y order
    change p.eval x≤p.eval y
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))
  have original : (steinerUnaryOriginalLateGraph graph).length≤X := by
    dsimp only [X,steinerUnaryThinServiceSimpleSourceLength]
    omega
  have prepared := thinFairIntervalFrameLength graph requests cutoffBits sample
  have left := increases steinerUnaryThinCanonicalSeedPacketsClock original
  have right := increases steinerUnaryThinServiceSelectionClock prepared
  simp only [steinerUnaryThinFairSelectionClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.add_le_add left right) 2

/-- On each supplied prefix, one native run returns the exact directed output word in polynomial time. -/
theorem steinerUnaryThinFairSelectionMachine_outputs {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (bits : NativeFairIntervalBits graph.toFinset) (suffix : List Bool) :
    let G := graph.toFinset
    let initial := steinerUnaryThinFairSelectionStart (steinerUnaryOriginalLateGraph graph) cutoffBits n
      (steinerUnaryThinChronologicalQueue requests) (steinerThinCanonicalSeedBitStream G bits++suffix)
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits
    let selected := steinerUnaryThinServiceFairIntervalRows G (binaryWordValue cutoffBits) bits requests
    ∃ final : NativeFairIntervalHost.Cfg,
      Nonempty (EvalsToInTime NativeFairIntervalHost.step initial (some final) (steinerUnaryThinFairSelectionClock.eval X)) ∧
      final.stk NativeFairIntervalHost.k₁ =
        (encodeSteinerUnaryCutRowStream selected).map (fun word => Sum.inl (Sum.inr (Sum.inl word))) := by
  intro G initial X selected
  have run := steinerUnaryThinFairSelectionMachine_sampled graph requests cutoffBits bits suffix
  dsimp only at run
  refine ⟨_,⟨⟨run.toEvalsTo,run.steps_le_m.trans (steinerUnaryThinFairSelectionClock_le graph requests cutoffBits _)⟩⟩,?_⟩
  exact steinerUnaryThinFairSelectionHalted_output _ _ _ _

private theorem thinFairIntervalFilterPrefix {A : Type*} (test : A → Bool) {D E : List A} (part : D<+:E) :
    D.filter test<+:E.filter test := by
  obtain ⟨tail,rfl⟩ := part
  exact ⟨tail.filter test,by rw [List.filter_append]⟩

/-- A fixed seed serves every feasible interval-thin request on every prefix with irrevocable purchases.
The expected size and tail bounds use the independent fair bits for the original fixed trace. -/
theorem theorem19_thin_native_fair_interval {n : ℕ} (G Z : Arcs (Fin n)) (sub : Z⊆G) (cutoff : ℕ)
    (requests : List (Fin n × Fin n))
    (feasible : ∀ d∈requests, (reachInterval G d).card≤cutoff → Reach Z d.1 d.2) :
    let output (bits : NativeFairIntervalBits G) (D : List (Fin n × Fin n)) :=
      (steinerUnaryThinServiceFairIntervalRows G cutoff bits D).toFinset
    let thin (D : List (Fin n × Fin n)) := D.filter fun d => decide ((reachInterval G d).card≤cutoff)
    let factor := thinRoundingFactor n (min n cutoff)
    let target := Real.exp 1*((factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    (∀ bits : NativeFairIntervalBits G, (steinerThinCanonicalSeedBitStream G bits).length≤2*G.card^2) ∧
    (∀ bits D, D<+:requests → output bits D⊆G ∧ Preserves G (output bits D) (thin D)) ∧
    (∀ bits D E, D<+:E → E<+:requests → output bits D⊆output bits E) ∧
    (∑ bits : NativeFairIntervalBits G, ((output bits requests).card:ℝ))/(Fintype.card (NativeFairIntervalBits G):ℝ)≤
      Real.exp 1*(((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card) ∧
    finiteProbability (univ.filter fun bits => target<(output bits requests).card)≤Real.exp 1*(2/(n:ℝ)^2) := by
  classical
  intro output thin factor target
  have within (d : Fin n × Fin n) (member : d∈thin requests) : (reachInterval G d).card≤cutoff :=
    of_decide_eq_true (List.mem_filter.mp member).2
  have simple (d : Fin n × Fin n) (member : d∈thin requests) (_ : d.1≠d.2) :
      (simpleRouteVertices G d).card≤cutoff :=
    (card_le_card (simpleRouteVertices_subset_interval G d)).trans (within d member)
  have legal (d : Fin n × Fin n) (member : d∈thin requests) : Reach Z d.1 d.2 :=
    feasible d (List.mem_filter.mp member).1 (within d member)
  obtain ⟨budget,valid,grows,mean,tail⟩ :=
    theorem19_thin_native_simple_routes_fair_bits G Z sub cutoff (thin requests) simple legal
  have same (bits : NativeFairIntervalBits G) (D : List (Fin n × Fin n)) :
      output bits D=(steinerUnaryThinServiceSimpleFairRows G cutoff bits (thin D)).toFinset := rfl
  have filteredPrefix {D E : List (Fin n × Fin n)} (part : D<+:E) : thin D<+:thin E :=
    thinFairIntervalFilterPrefix _ part
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro bits
    rw [steinerThinCanonicalSeedBitStream_length]
    exact budget
  · intro bits D part
    rw [same]
    exact valid bits (thin D) (filteredPrefix part)
  · intro bits D E part on
    rw [same,same]
    exact grows bits (thin D) (thin E) (filteredPrefix part) (filteredPrefix on)
  · simpa only [same] using mean
  · simpa only [same] using tail

end OnlineReachabilityPreservers
