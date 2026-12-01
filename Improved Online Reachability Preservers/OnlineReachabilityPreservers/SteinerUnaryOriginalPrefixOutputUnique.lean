import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixOutput

/-! A native prefix graph word determines one directed graph. -/

namespace OnlineReachabilityPreservers

private abbrev PrefixUniqueRows (n : ℕ) := List (Fin n × Fin n)
private abbrev PrefixUniqueEarly := SteinerForestScheduledLegEndpointSymbol
private abbrev PrefixUniqueSymbol := PrefixUniqueEarly ⊕ SteinerThinTraceSymbol

private def prefixUnaryFields : List (Option Bool) → ℕ → Option (List ℕ)
  | [], tally => if tally=0 then some [] else none
  | none::rest, tally => (prefixUnaryFields rest 0).map (tally::·)
  | some true::rest, tally => prefixUnaryFields rest (tally+1)
  | some false::_, _ => none

private def prefixUnaryPairs : List ℕ → Option (List (ℕ × ℕ))
  | [] => some []
  | [_] => none
  | a::b::rest => (prefixUnaryPairs rest).map ((a,b)::·)

private theorem prefixUnaryFields_replicate (n : ℕ) (rest : List (Option Bool)) (tally : ℕ) :
    prefixUnaryFields (List.replicate n (some true)++rest) tally=prefixUnaryFields rest (tally+n) := by
  induction n generalizing tally with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,prefixUnaryFields,ih]
    rw [Nat.add_right_comm,Nat.add_assoc]

private theorem prefixUnaryFields_rows (rows : List (ℕ × ℕ)) :
    prefixUnaryFields (encodeSteinerUnaryArcRows rows) 0=some (rows.flatMap fun row => [row.1,row.2]) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨a,b⟩
    simp only [encodeSteinerUnaryArcRows_cons,prefixUnaryFields_replicate,zero_add,prefixUnaryFields,ih,
      Option.map_some,List.flatMap_cons,List.cons_append,List.nil_append]

private theorem prefixUnaryPairs_rows (rows : List (ℕ × ℕ)) :
    prefixUnaryPairs (rows.flatMap fun row => [row.1,row.2])=some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨a,b⟩
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,prefixUnaryPairs,ih,Option.map_some]

private theorem prefixUnaryArcRows_injective : Function.Injective encodeSteinerUnaryArcRows := by
  let decode := fun word => (prefixUnaryFields word 0).bind prefixUnaryPairs
  have correct (rows : List (ℕ × ℕ)) : decode (encodeSteinerUnaryArcRows rows)=some rows := by
    change (prefixUnaryFields (encodeSteinerUnaryArcRows rows) 0).bind prefixUnaryPairs=some rows
    rw [prefixUnaryFields_rows]
    exact prefixUnaryPairs_rows rows
  intro left right same
  exact Option.some.inj ((correct left).symm.trans ((congrArg decode same).trans (correct right)))

private theorem prefixUniqueArcValues_injective {n : ℕ} : Function.Injective (@steinerUnaryArcValues n) := by
  intro left right same
  exact Prod.ext (Fin.ext (congrArg Prod.fst same)) (Fin.ext (congrArg Prod.snd same))

private theorem prefixUniqueHopCodes_injective {n : ℕ} : Function.Injective (@encodeSteinerUnaryGraphHopCodes n) := by
  intro left right same
  unfold encodeSteinerUnaryGraphHopCodes at same
  have frameEq := (List.map_injective_iff.mpr Sum.inr_injective) same
  change encodeSteinerUnaryArcEnumerationInput n++none::encodeSteinerUnaryArcRows (left.map steinerUnaryArcValues)=
    encodeSteinerUnaryArcEnumerationInput n++none::encodeSteinerUnaryArcRows (right.map steinerUnaryArcValues) at frameEq
  have rowsEq := List.cons.inj ((List.append_right_inj _).mp frameEq)
  exact (List.map_injective_iff.mpr prefixUniqueArcValues_injective) (prefixUnaryArcRows_injective rowsEq.2)

private theorem prefixUniqueOriginal_injective {n : ℕ} : Function.Injective (@steinerOriginalPrefixGraphOriginalWord n) := by
  intro left right same
  unfold steinerOriginalPrefixGraphOriginalWord at same
  have unwrap : Function.Injective (fun atom : SteinerUnaryCappedRowsSymbol =>
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr atom))) : PrefixUniqueSymbol)) := by
    intro a b eq
    simpa only [Sum.inr.injEq] using eq
  exact prefixUniqueHopCodes_injective ((List.map_injective_iff.mpr unwrap) same)

private theorem prefixUniqueCanonical_injective {n : ℕ} : Function.Injective (@steinerForestCanonicalRoundGraphWord n) := by
  intro left right same
  unfold steinerForestCanonicalRoundGraphWord at same
  have unwrap : Function.Injective (fun atom : SteinerUnaryCappedRowsSymbol =>
      (Sum.inr (Sum.inl (Sum.inr (Sum.inr atom))) : PrefixUniqueEarly)) := by
    intro a b eq
    simpa only [Sum.inr.injEq,Sum.inl.injEq] using eq
  have rows := prefixUniqueHopCodes_injective ((List.map_injective_iff.mpr unwrap) (List.cons.inj same).2)
  ext edge
  rw [← steinerPresentArcQueries_mem,← steinerPresentArcQueries_mem,rows]

private theorem prefixUniqueLate_injective {n : ℕ} : Function.Injective (@encodeSteinerUnaryThinReplyFoldArcs n) := by
  intro left right same
  have rows := (List.map_injective_iff.mpr Sum.inr_injective) same
  unfold encodeSteinerUnaryCutRowStream at rows
  have unwrap : Function.Injective steinerGraphSeedWordSymbol := by
    intro a b eq
    simpa only [steinerGraphSeedWordSymbol,Sum.inr.injEq] using eq
  exact (List.map_injective_iff.mpr prefixUniqueArcValues_injective)
    (prefixUnaryArcRows_injective ((List.map_injective_iff.mpr unwrap) rows))

private theorem prefixUniqueEarlySlice {n : ℕ} (early : Option (Arcs (Fin n))) (rows : PrefixUniqueRows n) :
    List.filterMap Sum.getLeft? (steinerUnaryPrefixPhasesGraphWord early rows)=
      (early.map steinerForestCanonicalRoundGraphWord).getD [] := by
  cases early <;> simp [steinerUnaryPrefixPhasesGraphWord,steinerUnaryPrefixEarlyGraphWord,List.filterMap_map,Function.comp_def]

private theorem prefixUniqueLateSlice {n : ℕ} (early : Option (Arcs (Fin n))) (rows : PrefixUniqueRows n) :
    List.filterMap Sum.getRight? (steinerUnaryPrefixPhasesGraphWord early rows)=encodeSteinerUnaryThinReplyFoldArcs rows := by
  cases early <;> simp [steinerUnaryPrefixPhasesGraphWord,steinerUnaryPrefixEarlyGraphWord,List.filterMap_map,Function.comp_def]

private theorem prefixUniqueEarlyOption {n : ℕ} :
    Function.Injective (fun early : Option (Arcs (Fin n)) => (early.map steinerForestCanonicalRoundGraphWord).getD []) := by
  intro left right same
  cases left <;> cases right
  · rfl
  · simp [steinerForestCanonicalRoundGraphWord] at same
  · simp [steinerForestCanonicalRoundGraphWord] at same
  · exact congrArg some (prefixUniqueCanonical_injective same)

private theorem prefixUniquePhases_noMarker {n : ℕ} (early : Option (Arcs (Fin n))) (late : PrefixUniqueRows n) :
    steinerOriginalPrefixGraphFallbackMarker∉steinerUnaryPrefixPhasesGraphWord early late := by
  rw [steinerUnaryPrefixPhasesGraphWord,List.mem_append]
  rintro (present|present)
  · cases early with
    | none => exact List.not_mem_nil present
    | some graph =>
      obtain ⟨atom,_,equal⟩ := List.mem_map.mp present
      cases equal
  · obtain ⟨_,present,equal⟩ := List.mem_map.mp present
    obtain ⟨_,_,source⟩ := List.mem_map.mp present
    rw [← source] at equal
    cases equal

/-- If two typed graph representations have the same native bytes, they denote the same directed edge set. -/
theorem SteinerUnaryPrefixGraphRep.eq_of_word_eq {n : ℕ} {first second : List PrefixUniqueSymbol}
    {left right : Arcs (Fin n)} (a : SteinerUnaryPrefixGraphRep n first left) (b : SteinerUnaryPrefixGraphRep n second right)
    (same : first=second) : left=right := by
  cases a with
  | original firstRows =>
    cases b with
    | original secondRows =>
      exact congrArg List.toFinset (prefixUniqueOriginal_injective (List.cons.inj same).2)
    | phases early late =>
      have present : steinerOriginalPrefixGraphFallbackMarker∈steinerUnaryPrefixPhasesGraphWord early late := by
        rw [← same]
        exact List.mem_cons_self
      exact (prefixUniquePhases_noMarker early late present).elim
  | phases leftEarly leftLate =>
    cases b with
    | original rows =>
      have present : steinerOriginalPrefixGraphFallbackMarker∈steinerUnaryPrefixPhasesGraphWord leftEarly leftLate := by
        rw [same]
        exact List.mem_cons_self
      exact (prefixUniquePhases_noMarker leftEarly leftLate present).elim
    | phases rightEarly rightLate =>
      have earlyEq := congrArg (List.filterMap Sum.getLeft?) same
      rw [prefixUniqueEarlySlice,prefixUniqueEarlySlice] at earlyEq
      have lateEq := congrArg (List.filterMap Sum.getRight?) same
      rw [prefixUniqueLateSlice,prefixUniqueLateSlice] at lateEq
      rw [prefixUniqueEarlyOption earlyEq,prefixUniqueLate_injective lateEq]

/-- The physical prefix output has an unambiguous graph interpretation. -/
theorem SteinerUnaryPrefixGraphRep.unique {n : ℕ} {word : List PrefixUniqueSymbol}
    {left right : Arcs (Fin n)} (a : SteinerUnaryPrefixGraphRep n word left) (b : SteinerUnaryPrefixGraphRep n word right) :
    left=right :=
  a.eq_of_word_eq b rfl

end OnlineReachabilityPreservers
