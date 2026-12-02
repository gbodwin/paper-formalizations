import OnlineReachabilityPreservers.SteinerThinFairBitDecoderWork
import OnlineReachabilityPreservers.SteinerThinSimpleTraceWork

/-! The simple-route thin preserver with a fixed, polynomial fair-bit budget. -/

namespace OnlineReachabilityPreservers

open Finset

private abbrev FairThinRows (n : ℕ) := List (Fin n × Fin n)
private abbrev FairThinGraph (n : ℕ) := {rows : FairThinRows n // rows.Nodup}
private abbrev ThinFairBits {V : Type*} (G : Arcs V) := G → Fin (thinModuloWidth G.card) → Bool

/-- Decode one fixed threshold vector and serve the revealed prefix. The cutoff
can be capped at the vertex count since every route support lies in the graph. -/
def thinRoundSimpleFairBitsWithWordWork {n : ℕ} (graph : FairThinGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (bits : ThinFairBits graph.val.toFinset) (requests : FairThinRows n) : Arcs (Fin n) × ℕ :=
  let sampled := thinThresholdsFromFairBitsWithWordWork graph.val.toFinset bits
  let served := thinRoundSimpleTraceWithWordWork graph (min τ n) index sampled.1 requests
  (served.1,sampled.2+served.2)

theorem thinRoundSimpleFairBitsWithWordWork_spec {n : ℕ} (graph : FairThinGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (bits : ThinFairBits graph.val.toFinset) (requests : FairThinRows n)
    (feasible : ∀ d ∈ requests, Reach graph.val.toFinset d.1 d.2) :
    let G := graph.val.toFinset
    let out := thinRoundSimpleFairBitsWithWordWork graph τ index bits requests
    out.1 = (thinRoundSimpleTraceWithWordWork graph (min τ n) index
      (thinThresholdsFromFairBits G bits) requests).1 ∧
    out.2 ≤ 10*G.card^2+G.card+3*requests.length+1+11*G.card+4+
      steinerThinServiceWorkPolynomial n G.card requests.length := by
  intro G out
  let decoded := thinThresholdsFromFairBitsWithWordWork G bits
  have same : decoded.1 = thinThresholdsFromFairBits G bits :=
    (thinThresholdsFromFairBitsWithWordWork_spec G bits).1
  have decodeWork : decoded.2 ≤ 10*G.card^2+G.card :=
    thinThresholdsFromFairBitsWithWordWork_bound G bits
  let served := thinRoundSimpleTraceWithWordWork graph (min τ n) index decoded.1 requests
  have serviceWork : served.2 ≤ 3*requests.length+1+11*G.card+4+
      steinerThinServiceWorkPolynomial n G.card requests.length :=
    (thinRoundSimpleTraceWithWordWork_spec graph (min τ n) index decoded.1 requests feasible).2
  constructor
  · change served.1 = _
    unfold served
    rw [same]
  · change decoded.2+served.2 ≤ _
    omega

/-- Theorem 19 with actual fair-bit inputs on each fixed feasible trace. One
fixed array governs every prefix. The bound covers arbitrary repetitions,
self-pairs and edgeless graphs. -/
theorem theorem19_thin_preserver_simple_routes_fair_bits {n : ℕ} (graph : FairThinGraph n)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (Z : Arcs (Fin n)) (sub : Z ⊆ graph.val.toFinset) (τ : ℕ) (requests : FairThinRows n)
    (thin : ∀ d ∈ requests, d.1 ≠ d.2 → (simpleRouteVertices graph.val.toFinset d).card ≤ τ)
    (feasible : ∀ d ∈ requests, Reach Z d.1 d.2) :
    let G := graph.val.toFinset
    let run (bits : ThinFairBits G) (D : FairThinRows n) := thinRoundSimpleFairBitsWithWordWork graph τ index bits D
    let factor := thinRoundingFactor n (min τ n)
    let target := Real.exp 1*((factor:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    G.card*thinModuloWidth G.card ≤ 2*G.card^2 ∧
    (∀ bits D, D <+: requests → (run bits D).1 ⊆ G ∧ Preserves G (run bits D).1 D ∧
      (run bits D).2 ≤ 10*G.card^2+G.card+3*D.length+1+11*G.card+4+
        steinerThinServiceWorkPolynomial n G.card D.length) ∧
    (∀ bits D E, D <+: E → E <+: requests → (run bits D).1 ⊆ (run bits E).1) ∧
    (∑ bits : ThinFairBits G, ((run bits requests).1.card:ℝ))/(Fintype.card (ThinFairBits G):ℝ) ≤
      Real.exp 1*(((factor:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card) ∧
    finiteProbability (univ.filter fun bits => target < (run bits requests).1.card) ≤
      Real.exp 1*(2/(n:ℝ)^2) := by
  classical
  intro G run factor target
  let sample (bits : ThinFairBits G) := thinThresholdsFromFairBits G bits
  let ideal (s : ThinSample G) (D : FairThinRows n) := thinRoundSimpleTraceWithWordWork graph (min τ n) index s D
  have bounded (d : Fin n × Fin n) (on : d ∈ requests) (ne : d.1 ≠ d.2) :
      (simpleRouteVertices G d).card ≤ min τ n := by
    apply le_min (thin d on ne)
    simpa only [Fintype.card_fin] using card_le_univ (simpleRouteVertices G d)
  have legal {D : FairThinRows n} (part : D <+: requests) : ∀ d ∈ D, Reach G d.1 d.2 :=
    fun d on => reach_mono sub (feasible d (part.subset on))
  have same (bits : ThinFairBits G) (D : FairThinRows n) (part : D <+: requests) :
      (run bits D).1 = (ideal (sample bits) D).1 :=
    (thinRoundSimpleFairBitsWithWordWork_spec graph τ index bits D (legal part)).1
  obtain ⟨idealCorrect,idealGrows,idealMean⟩ :=
    theorem19_thin_preserver_simple_routes graph index Z sub (min τ n) requests bounded feasible
  have all (bits : ThinFairBits G) (D : FairThinRows n) (part : D <+: requests) :
      (run bits D).1 ⊆ G ∧ Preserves G (run bits D).1 D ∧
        (run bits D).2 ≤ 10*G.card^2+G.card+3*D.length+1+11*G.card+4+
          steinerThinServiceWorkPolynomial n G.card D.length := by
    obtain ⟨within,preserved,_⟩ := idealCorrect (sample bits) D part
    refine ⟨?_,?_,(thinRoundSimpleFairBitsWithWordWork_spec graph τ index bits D (legal part)).2⟩
    · rw [same bits D part]
      exact within
    · rw [same bits D part]
      exact preserved
  have grows (bits : ThinFairBits G) (D E : FairThinRows n) (earlier : D <+: E)
      (part : E <+: requests) : (run bits D).1 ⊆ (run bits E).1 := by
    rw [same bits D (earlier.trans part),same bits E part]
    exact idealGrows (sample bits) D E earlier part
  refine ⟨thinModuloBudget_polynomial G.card,all,grows,?_⟩
  by_cases hasArcs : 0 < G.card
  · constructor
    · simp only [same _ _ List.prefix_rfl]
      exact (thinFairBitMean_le G (fun s => ((ideal s requests).1.card:ℝ))
        (fun _ => Nat.cast_nonneg _) hasArcs).trans
          (mul_le_mul_of_nonneg_left idealMean (Real.exp_nonneg 1))
    · let event := univ.filter fun s : ThinSample G => target < (ideal s requests).1.card
      have inverse : (univ.filter fun bits => target < (run bits requests).1.card) =
          thinFairBitPreimage G event := by
        ext bits
        simp only [thinFairBitPreimage,event,mem_filter,mem_univ,true_and,same bits requests List.prefix_rfl,sample]
      have idealUpper : thinProbability G event ≤ 2/(n:ℝ)^2 :=
        theorem19_thin_preserver_simple_routes_high_probability graph index Z sub (min τ n) requests bounded feasible
      rw [inverse]
      exact (thinFairBitProbability_le G event hasArcs).trans
        (mul_le_mul_of_nonneg_left idealUpper (Real.exp_nonneg 1))
  · have zero (bits : ThinFairBits G) : (run bits requests).1.card = 0 := by
      have below := card_le_card (all bits requests List.prefix_rfl).1
      omega
    constructor
    · simp only [zero,Nat.cast_zero,sum_const_zero,zero_div]
      dsimp only [factor]
      positivity
    · have empty : (univ.filter fun bits => target < (run bits requests).1.card) = ∅ := by
        have targetNonnegative : 0 ≤ target := by dsimp only [target,factor]; positivity
        ext bits
        simp only [zero,Nat.cast_zero,not_lt.mpr targetNonnegative,filter_false,notMem_empty]
      rw [empty]
      simp only [finiteProbability,card_empty,Nat.cast_zero,zero_div]
      positivity

end OnlineReachabilityPreservers
