import OnlineReachabilityPreservers.SteinerBitSeed
import OnlineReachabilityPreservers.SteinerNativeSeedIndexOrders
import OnlineReachabilityPreservers.SteinerThinReplay

/-! Align the native arc order with the exact per-arc seed fields used
by thin-demand rounding. -/

namespace OnlineReachabilityPreservers

/-- Pair each canonical arc row with the seed record at its position. -/
def steinerCanonicalArcSeedRows {n : ℕ} (G : Arcs (Fin n)) (records : List (Fin G.card × ℕ)) :
    List ((Fin n × Fin n) × (Fin G.card × ℕ)) :=
  (steinerPresentArcQueries G).zip records

/-- The canonical pair and its seed record share an index in Fin |E|. -/
theorem steinerCanonicalArcSeedRows_ofFn {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) :
    steinerCanonicalArcSeedRows G (List.ofFn records) =
      List.ofFn (fun i => (((steinerArcIndex G).symm i).val,records i)) := by
  apply List.ext_getElem
  · simp [steinerCanonicalArcSeedRows,steinerPresentArcQueries_length]
  · intro i present someRecord
    simp only [steinerCanonicalArcSeedRows,List.getElem_zip,List.getElem_ofFn]
    apply Prod.ext
    · exact steinerPresentArcQueries_get G ⟨i,by simpa only [List.length_ofFn] using someRecord⟩
    · rfl

/-- A full source set of seed records keeps precisely one row per graph arc. -/
theorem steinerCanonicalArcSeedRows_length {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) :
    (steinerCanonicalArcSeedRows G (List.ofFn records)).length = G.card := by
  rw [steinerCanonicalArcSeedRows_ofFn,List.length_ofFn]

/-- Canonically decoded arc records give exactly the original thin seed
at each directed pair together with that same arc's rejection count. -/
theorem steinerCanonicalArcSeedRows_decoded {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (coordinates : EarlySeedCoordinate G h ≃ Fin (Fintype.card (EarlySeedCoordinate G h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n)))
    (seed : EarlyRoundSample G h × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G)
    (rejections : (Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) (tail : List Bool) :
    let fields := completeSteinerSeedFieldLists G h coordinates vertices (steinerArcIndex G) (seed,rejections,tail)
    steinerCanonicalArcSeedRows G fields.2.2.1 =
      List.ofFn (fun i =>
        let arc := (steinerArcIndex G).symm i
        (arc.val,seed.2.2 arc,rejections.2 arc)) := by
  exact steinerCanonicalArcSeedRows_ofFn G (fun i =>
    let arc := (steinerArcIndex G).symm i
    (seed.2.2 arc,rejections.2 arc))

/-- Projecting the threshold values yields the exact ordered cache
used by the source thin-demand solver. -/
theorem steinerCanonicalArcSeedRows_thresholdList {n : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) :
    let arcs := steinerArcIndex G
    let records := List.ofFn (fun i => (sample (arcs.symm i),rejections (arcs.symm i)))
    (steinerCanonicalArcSeedRows G records).map (fun row => (row.1,row.2.1.val)) =
      (prepareThinThresholdListByIndexWithWordWork G G.card rfl arcs (sample ∘ arcs.symm)).1.val := by
  dsimp only
  rw [steinerCanonicalArcSeedRows_ofFn,List.map_ofFn]
  let values (i : Fin G.card) := (((steinerArcIndex G).symm i).val,(sample ((steinerArcIndex G).symm i)).val)
  change List.ofFn values = (tabulateFinRowsWithWordWork G.card values).1
  rw [tabulateFinRowsWithWordWork_spec]
  simp [List.finRange,Function.comp_def]

/-- The same projection gives the exact threshold set used by rounding,
independently of the number of proposals rejected at each arc. -/
theorem steinerCanonicalArcSeedRows_thresholdSet {n : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) :
    let arcs := steinerArcIndex G
    let records := List.ofFn (fun i => (sample (arcs.symm i),rejections (arcs.symm i)))
    ((steinerCanonicalArcSeedRows G records).map (fun row => (row.1,row.2.1.val))).toFinset =
      (prepareThinThresholdRowsWithSeedReads G G.card sample).1 := by
  dsimp only
  rw [steinerCanonicalArcSeedRows_thresholdList]
  have source := (prepareThinThresholdListByIndexWithWordWork_spec G G.card rfl (steinerArcIndex G)
    (sample ∘ (steinerArcIndex G).symm)).1
  rw [source,prepareThinThresholdRowsByIndex_eq]
  congr 2
  funext arc
  simp

end OnlineReachabilityPreservers
