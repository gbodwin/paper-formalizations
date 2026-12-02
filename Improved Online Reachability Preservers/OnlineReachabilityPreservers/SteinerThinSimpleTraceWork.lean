import OnlineReachabilityPreservers.SteinerThinSimplePathSupport
import OnlineReachabilityPreservers.SteinerThinStandaloneWork

/-! An online word evaluator for the promise that each non-self demand has a
small set of vertices on simple routes in the original graph. -/

namespace OnlineReachabilityPreservers

private abbrev SimpleThinRows (n : ℕ) := List (Fin n × Fin n)
private abbrev SimpleThinGraph (n : ℕ) := {rows : SimpleThinRows n // rows.Nodup}

private def thinNonselfWithWordWork {n : ℕ} : SimpleThinRows n → SimpleThinRows n × ℕ
  | [] => ([],1)
  | d::D =>
    let (kept,work) := thinNonselfWithWordWork D
    if d.1=d.2 then (kept,work+2) else (d::kept,work+3)

private theorem thinNonselfWithWordWork_spec {n : ℕ} (D : SimpleThinRows n) :
    let out := thinNonselfWithWordWork D
    out.1=D.filter (fun d => decide (d.1≠d.2)) ∧ out.2≤3*D.length+1 := by
  induction D with
  | nil => simp [thinNonselfWithWordWork]
  | cons d D ih =>
    obtain ⟨rows,work⟩ := ih
    by_cases same : d.1=d.2
    · simp [thinNonselfWithWordWork,same,rows]
      omega
    · simp [thinNonselfWithWordWork,same,rows]
      omega

/-- Drop self-pairs, then run the existing interval-based cut-cover and rounding
evaluator on the remaining requests with the same sample. -/
def thinRoundSimpleTraceWithWordWork {n : ℕ} (graph : SimpleThinGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card) (sample : ThinSample graph.val.toFinset)
    (D : SimpleThinRows n) : Arcs (Fin n) × ℕ :=
  let kept := thinNonselfWithWordWork D
  let out := thinRoundFromIndexedSampleWithWordWork graph τ index sample kept.1
  (out.1,kept.2+out.2)

theorem thinRoundSimpleTraceWithWordWork_spec {n : ℕ} (graph : SimpleThinGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card) (sample : ThinSample graph.val.toFinset)
    (D : SimpleThinRows n) (feasible : ∀ d∈D, Reach graph.val.toFinset d.1 d.2) :
    let G := graph.val.toFinset
    let out := thinRoundSimpleTraceWithWordWork graph τ index sample D
    out.1=thinRoundRun G (thinRoundingFactor n τ) sample (D.filter fun d => decide (d.1≠d.2)) ∧
      out.2≤3*D.length+1+11*G.card+4+steinerThinServiceWorkPolynomial n G.card D.length := by
  intro G out
  let kept := thinNonselfWithWordWork D
  obtain ⟨same,clock⟩ := thinNonselfWithWordWork_spec D
  change kept.1=D.filter (fun d => decide (d.1≠d.2)) at same
  have legal : ∀ d∈kept.1,Reach G d.1 d.2 := by
    rw [same]
    exact fun d on => feasible d (List.mem_filter.mp on).1
  obtain ⟨exactGraph,work⟩ := thinRoundFromIndexedSampleWithWordWork_spec graph τ index sample kept.1 legal
  have length : kept.1.length≤D.length := by
    rw [same]
    exact List.length_filter_le ..
  have widen : steinerThinServiceWorkPolynomial n G.card kept.1.length ≤
      steinerThinServiceWorkPolynomial n G.card D.length := by
    unfold steinerThinServiceWorkPolynomial steinerThinIntervalWorkPolynomial
      steinerThinResidualRouteWorkPolynomial steinerStreamingThinWorkPolynomial
    gcongr
  constructor
  · change (thinRoundFromIndexedSampleWithWordWork graph τ index sample kept.1).1=_
    rw [exactGraph,same]
  · change kept.2+(thinRoundFromIndexedSampleWithWordWork graph τ index sample kept.1).2≤_
    change kept.2≤3*D.length+1 at clock
    change (thinRoundFromIndexedSampleWithWordWork graph τ index sample kept.1).2≤
      11*G.card+4+steinerThinServiceWorkPolynomial n G.card kept.1.length at work
    omega

/-- Theorem 19 under the simple-route promise on any fixed feasible trace, including
repeated arrivals and self-pairs. The same sample is used at all prefixes.
The executable program does not compute the simple-route support. -/
theorem theorem19_thin_preserver_simple_routes {n : ℕ} (graph : SimpleThinGraph n)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (Z : Arcs (Fin n)) (sub : Z⊆graph.val.toFinset) (τ : ℕ) (requests : SimpleThinRows n)
    (thin : ∀ d∈requests, d.1≠d.2 → (simpleRouteVertices graph.val.toFinset d).card≤τ)
    (feasible : ∀ d∈requests, Reach Z d.1 d.2) :
    let G := graph.val.toFinset
    let run (sample : ThinSample G) (D : SimpleThinRows n) := thinRoundSimpleTraceWithWordWork graph τ index sample D
    (∀ sample D, D <+: requests → (run sample D).1⊆G ∧ Preserves G (run sample D).1 D ∧
      (run sample D).2≤3*D.length+1+11*G.card+4+steinerThinServiceWorkPolynomial n G.card D.length) ∧
    (∀ sample D E, D <+: E → E <+: requests → (run sample D).1⊆(run sample E).1) ∧
    thinMean G (fun sample => (run sample requests).1)≤
      ((thinRoundingFactor n τ:ℝ)*((G.card.log2:ℝ)+2)+1)*Z.card := by
  intro G run
  let kept (D : SimpleThinRows n) := D.filter (fun d => decide (d.1≠d.2))
  have legal {D : SimpleThinRows n} (part : D <+: requests) :
      ∀ d∈D, Reach G d.1 d.2 := fun d on => reach_mono sub (feasible d (part.subset on))
  have legalKept {D : SimpleThinRows n} (part : D <+: requests) :
      ∀ d∈kept D, Reach G d.1 d.2 := fun d on => legal part d (List.mem_filter.mp on).1
  have exactRun (sample : ThinSample G) (D : SimpleThinRows n) (part : D <+: requests) :
      (run sample D).1 = thinRoundRun G (thinRoundingFactor n τ) sample (kept D) :=
    (thinRoundSimpleTraceWithWordWork_spec graph τ index sample D (legal part)).1
  constructor
  · intro sample D part
    have work := (thinRoundSimpleTraceWithWordWork_spec graph τ index sample D (legal part)).2
    obtain ⟨within,served⟩ := thinRoundRun_correct G (thinRoundingFactor n τ) sample (kept D) (legalKept part)
    rw [exactRun sample D part]
    refine ⟨within,?_,work⟩
    intro d on
    by_cases diag : d.1=d.2
    · have trivial (H : Arcs (Fin n)) : Reach H d.1 d.2 := diag ▸ Relation.ReflTransGen.refl
      exact ⟨fun _ => trivial G,fun _ => trivial _⟩
    · exact served d (List.mem_filter.mpr ⟨on,decide_eq_true diag⟩)
  constructor
  · intro sample D E grows part
    rw [exactRun sample D (grows.trans part),exactRun sample E part]
    have after : kept D <+: kept E := by
      obtain ⟨tail,rfl⟩ := grows
      unfold kept
      rw [List.filter_append]
      exact List.prefix_append _ _
    exact thinRoundRun_prefix G (thinRoundingFactor n τ) sample after (legalKept part)
  · have exactGraph (sample : ThinSample G) :=
      exactRun sample requests List.prefix_rfl
    simp only [exactGraph]
    have stillThin : ∀ d∈kept requests, (simpleRouteVertices G d).card≤τ :=
      fun d on => thin d (List.mem_filter.mp on).1 (of_decide_eq_true (List.mem_filter.mp on).2)
    have nonself : ∀ d∈kept requests, d.1≠d.2 :=
      fun d on => of_decide_eq_true (List.mem_filter.mp on).2
    have comparison : ∀ d∈kept requests, Reach Z d.1 d.2 :=
      fun d on => feasible d (List.mem_filter.mp on).1
    simpa only [Fintype.card_fin] using
      thinRoundRun_competitive_simple G Z sub τ (kept requests) stillThin nonself comparison

/-- The same executable evaluator also attains the thin competitive
size bound outside a set of samples of probability at most 2/n². -/
theorem theorem19_thin_preserver_simple_routes_high_probability {n : ℕ} (graph : SimpleThinGraph n)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (Z : Arcs (Fin n)) (sub : Z⊆graph.val.toFinset) (τ : ℕ) (requests : SimpleThinRows n)
    (thin : ∀ d∈requests, d.1≠d.2 → (simpleRouteVertices graph.val.toFinset d).card≤τ)
    (feasible : ∀ d∈requests, Reach Z d.1 d.2) :
    let G := graph.val.toFinset
    let target := Real.exp 1*((thinRoundingFactor n τ:ℝ)*((G.card.log2:ℝ)+2)*Z.card)
    thinProbability G (Finset.univ.filter fun sample =>
      target < (thinRoundSimpleTraceWithWordWork graph τ index sample requests).1.card) ≤ 2/(n:ℝ)^2 := by
  intro G target
  let kept := requests.filter (fun d => decide (d.1≠d.2))
  have legal : ∀ d∈requests, Reach G d.1 d.2 :=
    fun d present => reach_mono sub (feasible d present)
  have exactGraph (sample : ThinSample G) :=
    (thinRoundSimpleTraceWithWordWork_spec graph τ index sample requests legal).1
  have onKept (d : Fin n × Fin n) (on : d∈kept) : d∈requests ∧ d.1≠d.2 :=
    ⟨(List.mem_filter.mp on).1,of_decide_eq_true (List.mem_filter.mp on).2⟩
  have event :
      (Finset.univ.filter fun sample => target < (thinRoundSimpleTraceWithWordWork graph τ index sample requests).1.card) =
        thinRoundAbove G (thinRoundingFactor n τ) kept target := by
    ext sample
    simp [thinRoundAbove,kept,G,exactGraph sample]
  rw [event]
  simpa only [Fintype.card_fin] using thinRoundRun_high_probability_simple G Z sub τ kept
    (fun d on => thin d (onKept d on).1 (onKept d on).2) (fun d on => (onKept d on).2)
    (fun d on => feasible d (onKept d on).1)

end OnlineReachabilityPreservers
