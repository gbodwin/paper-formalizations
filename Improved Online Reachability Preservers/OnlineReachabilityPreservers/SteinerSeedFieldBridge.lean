import OnlineReachabilityPreservers.SteinerBitSeed
import OnlineReachabilityPreservers.SteinerSeedIndexBatchMachine

/-! Relate the native component readers to the exact source decoder. -/

namespace OnlineReachabilityPreservers

theorem consumeSteinerSeedWords_fieldList (width count : ℕ) (bits : List Bool) :
    consumeSteinerSeedWords width count bits = consumeSteinerFieldList (consumeFairWord width) count bits := by
  induction count generalizing bits with
  | zero => simp [consumeSteinerSeedWords]
  | succ count ih =>
    rw [consumeSteinerSeedWords,consumeSteinerFieldList_succ]
    simp only [ih]

theorem consumeSteinerSeedIndices_fieldList (population count : ℕ) (bits : List Bool) :
    consumeSteinerSeedIndices population count bits = consumeSteinerFieldList (consumeFairIndex population) count bits := by
  induction count generalizing bits with
  | zero => simp [consumeSteinerSeedIndices]
  | succ count ih =>
    rw [consumeSteinerSeedIndices,consumeSteinerFieldList_succ]
    simp only [ih]

/-- The three native readers give exactly the source field lists on
the same tape, including every rejection count, the suffix and exhaustion. -/
theorem decodeSteinerSeedFieldLists_machineReaders (width early vertices hubs arcs : ℕ) (bits : List Bool) :
    decodeSteinerSeedFieldLists width early vertices hubs arcs bits =
      (consumeSteinerSeedWords width early bits).bind fun first =>
        (consumeSteinerSeedIndices vertices hubs first.2).bind fun second =>
          (consumeSteinerSeedIndices arcs arcs second.2).map fun third =>
            (first.1,second.1,third.1,third.2) := by
  simp only [decodeSteinerSeedFieldLists,consumeSteinerSeedWords_fieldList,consumeSteinerSeedIndices_fieldList]

end OnlineReachabilityPreservers
