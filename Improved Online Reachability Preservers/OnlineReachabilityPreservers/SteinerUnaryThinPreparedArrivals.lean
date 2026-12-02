import OnlineReachabilityPreservers.SteinerThinOriginalTraceWork
import OnlineReachabilityPreservers.SteinerUnaryThinTraceForFactor

/-! Match the native prepared-frame output to the online thin controller on arbitrary arrivals. -/

namespace OnlineReachabilityPreservers

private abbrev ThinPreparedArrivals (n : ℕ) := List (Fin n × Fin n)

/-- The native service and fallback use just the admitted chronological thin requests. -/
def steinerUnaryThinPreparedGraph {n : ℕ} (G : Arcs (Fin n)) (threshold : ℕ) (sample : ThinSample G)
    (arrivals : ThinPreparedArrivals n) : Arcs (Fin n) :=
  (steinerUnaryThinSelectedRowsForFactor G (thinRoundingFactor n threshold) sample (fun _ => 0)
    (thinStandaloneArrivals G threshold arrivals)).toFinset

/-- The native prepared output agrees with the checked word evaluator on the same raw prefix and sample. -/
theorem steinerUnaryThinPreparedGraph_eq_word {n : ℕ} (graph : {rows : ThinPreparedArrivals n // rows.Nodup})
    (threshold : ℕ) (sample : ThinSample graph.val.toFinset) (arrivals : ThinPreparedArrivals n)
    (feasible : ∀ d ∈ arrivals, (reachInterval graph.val.toFinset d).card ≤ threshold →
      Reach graph.val.toFinset d.1 d.2) :
    steinerUnaryThinPreparedGraph graph.val.toFinset threshold sample arrivals =
      (thinRoundArbitraryTraceWithWordWork graph threshold (steinerArcIndex graph.val.toFinset) sample arrivals).1 := by
  let G := graph.val.toFinset
  let admitted := thinStandaloneArrivals G threshold arrivals
  have reachable (d : Fin n × Fin n) (present : d ∈ admitted) : Reach G d.1 d.2 := by
    obtain ⟨arrived, thin, _⟩ := mem_thinStandaloneArrivals.mp present
    exact feasible d arrived thin
  have native := steinerUnaryThinSelectedRowsForFactor_set G (thinRoundingFactor n threshold)
    sample (fun _ => 0) admitted reachable
  have source := (thinRoundArbitraryTraceWithWordWork_spec graph threshold
    (steinerArcIndex G) sample arrivals feasible).1
  exact native.trans source.symm

/-- For every raw prefix, the graph returned after admission and native service satisfies
the same preservation, irrevocability and expected bound as the source controller. -/
theorem theorem19_thin_prepared_native_graphs {n : ℕ}
    (graph : {rows : ThinPreparedArrivals n // rows.Nodup})
    (Z : Arcs (Fin n)) (sub : Z ⊆ graph.val.toFinset) (threshold : ℕ)
    (arrivals : ThinPreparedArrivals n)
    (feasible : ∀ d ∈ arrivals, (reachInterval graph.val.toFinset d).card ≤ threshold → Reach Z d.1 d.2) :
    let G := graph.val.toFinset
    let output := steinerUnaryThinPreparedGraph G threshold
    let thin (D : ThinPreparedArrivals n) := D.filter fun d => decide ((reachInterval G d).card ≤ threshold)
    (∀ sample D, D <+: arrivals → output sample D ⊆ G ∧ Preserves G (output sample D) (thin D)) ∧
    (∀ sample D E, D <+: E → E <+: arrivals → output sample D ⊆ output sample E) ∧
    thinMean G (fun sample => output sample arrivals) ≤
      ((thinRoundingFactor n threshold : ℝ)*((G.card.log2 : ℝ)+2)+1)*Z.card := by
  intro G output thin
  let evaluate (sample : ThinSample G) (D : ThinPreparedArrivals n) :=
    thinRoundArbitraryTraceWithWordWork graph threshold (steinerArcIndex G) sample D
  have agreement (sample : ThinSample G) {D : ThinPreparedArrivals n} (part : D <+: arrivals) :
      output sample D = (evaluate sample D).1 :=
    steinerUnaryThinPreparedGraph_eq_word graph threshold sample D
      (fun d on fits => reach_mono sub (feasible d (part.subset on) fits))
  obtain ⟨valid, monotone, cost⟩ := theorem19_thin_preserver_arbitrary_arrivals graph (steinerArcIndex G)
    Z sub threshold arrivals feasible
  refine ⟨?_,?_,?_⟩
  · intro sample D part
    rw [agreement sample part]
    exact ⟨(valid sample D part).1,(valid sample D part).2.1⟩
  · intro sample D E grows part
    rw [agreement sample (grows.trans part),agreement sample part]
    exact monotone sample D E grows part
  · have graphs : (fun sample => output sample arrivals) = fun sample => (evaluate sample arrivals).1 :=
      funext fun sample => agreement sample List.prefix_rfl
    rw [graphs]
    exact cost

end OnlineReachabilityPreservers
