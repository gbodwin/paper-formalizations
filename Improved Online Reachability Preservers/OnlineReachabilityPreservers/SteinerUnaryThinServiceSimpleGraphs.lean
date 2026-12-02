import OnlineReachabilityPreservers.SteinerThinRescaledThresholds
import OnlineReachabilityPreservers.SteinerThinSimplePathSupport
import OnlineReachabilityPreservers.SteinerUnaryThinServiceOriginalGraphs

/-! Serve all promised requests through the native selector at the chosen rounding factor. -/

namespace OnlineReachabilityPreservers

open Finset StateTransition Turing

/-- At the vertex-count cutoff, admitting requests keeps exactly their first non-self occurrences. -/
theorem thinStandaloneArrivals_dimension {n : ℕ} (G : Arcs (Fin n)) (requests : List (Fin n × Fin n)) :
    thinStandaloneArrivals G n requests=distinctNonselfTrace requests := by
  have fits (d : Fin n × Fin n) : (reachInterval G d).card≤n := by
    simpa only [Fintype.card_fin] using card_le_univ (reachInterval G d)
  simp only [thinStandaloneArrivals,fits,decide_true,List.filter_true]

/-- Prepare the supplied threshold vector for an admission cutoff equal to the vertex count. -/
def steinerUnaryThinServiceSimpleThresholdRows {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ)
    (sample : ThinSample G) : List (BinaryThinThresholdRow n) :=
  steinerThinRescaleThresholdRows (thinRoundingFactor n (min n cutoff)) (thinRoundingFactor n n)
    (steinerUnaryThinServiceThresholdRows G sample)

/-- The chosen graph represents rounding at the clipped user cutoff. -/
def steinerUnaryThinServiceSimpleRows {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ) (sample : ThinSample G)
    (arrivals : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  steinerUnaryThinSelectedRowsForFactor G (thinRoundingFactor n (min n cutoff)) sample (fun _ => 0)
    (distinctNonselfTrace arrivals)

/-- Replay all first non-self requests on the native selector using the re-encoded supplied thresholds. -/
noncomputable def steinerUnaryThinServiceSelectionMachine_simple {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (cutoff : ℕ) (sample : ThinSample graph.toFinset) :
    let G := graph.toFinset
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := distinctNonselfTrace requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n cutoff)
    let admittedFactor := thinRoundingFactor n n
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n G.card
    let rows := steinerUnaryThinServiceThresholdRows G sample
    let samples := steinerUnaryThinServiceSimpleThresholdRows G cutoff sample
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys G.card.bits factor.bits rows G.card kept cells
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample (fun _ => 0) kept
    let replayed := steinerUnaryThinServiceReplayHalted raw n.bits n history (encodeSteinerUnaryCutRowStream kept)
      admittedFactor (encodeSteinerUnaryCutRowStream arcs) G.card sampleWord
      (steinerUnaryThinLiveTable result.2).reverse result.1.reverse
    let selected := steinerUnaryThinServiceSimpleRows G cutoff sample requests
    EvalsToInTime steinerUnaryThinServiceSelectionMachine.step
      (steinerUnaryThinServiceSelectionStart raw n.bits n (steinerUnaryThinChronologicalQueue requests) sampleWord)
      (some (steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs selected)
        (steinerUnaryThinReplyFoldMarkers replies)))
      (steinerUnaryThinServiceSelectionClock.eval (steinerUnaryThinServiceReplayInputLength graph requests n.bits samples)) := by
  intro G raw kept history factor admittedFactor arcs keys cells rows samples sampleWord result replies replayed selected
  have positive (t : ℕ) : 0< thinRoundingFactor n t := by unfold thinRoundingFactor; omega
  have exactRecords :
      steinerThinNativeTraceFrom arcs keys G.card.bits admittedFactor.bits samples G.card kept cells=result :=
    steinerThinNativeTraceFrom_rescale factor admittedFactor (positive _) (positive _)
      arcs keys G.card.bits rows G.card kept cells
  have exactReplies :
      steinerThinServiceRepliesFrom arcs keys G.card.bits admittedFactor.bits samples G.card kept cells=replies :=
    steinerThinServiceRepliesFrom_rescale factor admittedFactor (positive _) (positive _)
      arcs keys G.card.bits rows G.card kept cells
  have run := steinerUnaryThinServiceSelectionMachine_polytime graph requests n.bits samples
  dsimp only at run
  simp only [steinerUnaryBinaryWord_value,thinStandaloneArrivals_dimension,min_self] at run
  rw [exactRecords,exactReplies] at run
  exact run

/-- On simple-route-thin demands, the native output has the mean and tail bounds
and preserves every feasible prefix for each supplied threshold vector. -/
theorem theorem19_thin_native_simple_routes {n : ℕ} (G Z : Arcs (Fin n)) (sub : Z⊆G) (cutoff : ℕ)
    (requests : List (Fin n × Fin n))
    (thin : ∀ d∈requests, d.1≠d.2 → (simpleRouteVertices G d).card≤cutoff)
    (feasible : ∀ d∈requests, Reach Z d.1 d.2) :
    let output (sample : ThinSample G) (D : List (Fin n × Fin n)) :=
      (steinerUnaryThinServiceSimpleRows G cutoff sample D).toFinset
    let factor := thinRoundingFactor n (min n cutoff)
    let target := Real.exp 1*((factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    (∀ sample D, D<+:requests → output sample D⊆G ∧ Preserves G (output sample D) D) ∧
    (∀ sample D E, D<+:E → E<+:requests → output sample D⊆output sample E) ∧
    thinMean G (fun sample => output sample requests)≤((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card ∧
    thinProbability G (univ.filter fun sample => target<(output sample requests).card)≤2/(n:ℝ)^2 := by
  classical
  intro output factor target
  let clipped := min n cutoff
  let kept := distinctNonselfTrace requests
  have servedByZ {D : List (Fin n × Fin n)} (part : D<+:requests) (d : Fin n × Fin n)
      (on : d∈distinctNonselfTrace D) : Reach Z d.1 d.2 :=
    feasible d (part.subset (mem_distinctNonselfTrace.mp on).1)
  have legal {D : List (Fin n × Fin n)} (part : D<+:requests) (d : Fin n × Fin n)
      (on : d∈distinctNonselfTrace D) : Reach G d.1 d.2 :=
    reach_mono sub (servedByZ part d on)
  have exactGraph (sample : ThinSample G) {D : List (Fin n × Fin n)} (part : D<+:requests) :
      output sample D=thinRoundRun G factor sample (distinctNonselfTrace D) :=
    steinerUnaryThinSelectedRowsForFactor_set G factor sample (fun _ => 0) _ (legal part)
  have bounded (d : Fin n × Fin n) (on : d∈kept) : (simpleRouteVertices G d).card≤clipped := by
    have inside := mem_distinctNonselfTrace.mp on
    refine le_min ?_ (thin d inside.1 inside.2)
    simpa only [Fintype.card_fin] using card_le_univ (simpleRouteVertices G d)
  have noSelf (d : Fin n × Fin n) (on : d∈kept) : d.1≠d.2 := (mem_distinctNonselfTrace.mp on).2
  refine ⟨?_,?_,?_,?_⟩
  · intro sample D part
    rw [exactGraph sample part]
    obtain ⟨within,preserves⟩ := thinRoundRun_correct G factor sample (distinctNonselfTrace D) (legal part)
    refine ⟨within,?_⟩
    intro d on
    by_cases same : d.1=d.2
    · have diagonal (H : Arcs (Fin n)) : Reach H d.1 d.2 := same ▸ Relation.ReflTransGen.refl
      exact ⟨fun _ => diagonal G,fun _ => diagonal _⟩
    · exact preserves d (mem_distinctNonselfTrace.mpr ⟨on,same⟩)
  · intro sample D E part on
    rw [exactGraph sample (part.trans on),exactGraph sample on]
    exact thinRoundRun_prefix G factor sample (distinctNonselfTrace_prefix part) (legal on)
  · have bound := thinRoundRun_competitive_simple G Z sub clipped kept bounded noSelf
      (servedByZ List.prefix_rfl)
    simpa only [exactGraph _ List.prefix_rfl,Fintype.card_fin,factor] using bound
  · have bound := thinRoundRun_high_probability_simple G Z sub clipped kept bounded noSelf
      (servedByZ List.prefix_rfl)
    simpa only [thinRoundAbove,exactGraph _ List.prefix_rfl,Fintype.card_fin,factor,target] using bound

end OnlineReachabilityPreservers
