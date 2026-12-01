import OnlineReachabilityPreservers.SteinerUnarySccLiftUpdateMachine

/-! Collect the exact source representatives for a directed list of quotient arcs. -/

namespace OnlineReachabilityPreservers

private abbrev SccLiftChoicesArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftChoicesRecord (n : ℕ) := SccLiftChoicesArc n × SccLiftChoicesArc n

/-- Lift the projected keys in order, including repeated keys and omitting absent representatives. -/
def steinerUnarySccLiftChoices {n : ℕ} (records : List (SccLiftChoicesRecord n)) (keys : List (SccLiftChoicesArc n)) :
    List (SccLiftChoicesArc n) :=
  keys.flatMap fun key => (steinerUnarySccLiftRepresentative key records).toList

/-- The chosen original rows give exactly the source lift on quotient crossings. -/
theorem steinerUnarySccLiftChoices_graph {n : ℕ} (graph : List (SccLiftChoicesArc n)) (keys : List (SccLiftChoicesArc n))
    (crossing : ∀ key ∈ keys, key.1 ≠ key.2) :
    (steinerUnarySccLiftChoices (steinerUnarySccCondensationCrossings graph) keys).toFinset =
      liftedArcs graph.toFinset keys.toFinset := by
  ext arc
  simp only [steinerUnarySccLiftChoices,List.mem_toFinset,List.mem_flatMap,liftedArcs,Finset.mem_biUnion]
  constructor
  · rintro ⟨key,inside,present⟩
    refine ⟨key,inside,?_⟩
    rw [← steinerUnarySccLiftRepresentative_exact graph key (crossing key inside),List.mem_toFinset]
    exact present
  · rintro ⟨key,inside,present⟩
    refine ⟨key,inside,?_⟩
    rw [← steinerUnarySccLiftRepresentative_exact graph key (crossing key inside),List.mem_toFinset] at present
    exact present

private theorem sccLiftChoicesRowStream_append {n : ℕ} (a b : List (SccLiftChoicesArc n)) :
    encodeSteinerUnaryCutRowStream (a++b) = encodeSteinerUnaryCutRowStream a++encodeSteinerUnaryCutRowStream b := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem sccLiftChoicesOption_reversed {n : ℕ} (value : Option (SccLiftChoicesArc n)) :
    (encodeSteinerUnaryCutRowStream value.toList).reverse = encodeSteinerUnarySccLiftBest value := by
  cases value <;> rfl

/-- Prepending each complete reversed chosen word accumulates the answer in reverse order. -/
theorem steinerUnarySccLiftChoices_reverse_cons {n : ℕ} (records : List (SccLiftChoicesRecord n))
    (key : SccLiftChoicesArc n) (keys : List (SccLiftChoicesArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records (key::keys))).reverse =
      (encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)).reverse++
        encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key records) := by
  simp only [steinerUnarySccLiftChoices,List.flatMap_cons,sccLiftChoicesRowStream_append,List.reverse_append,
    sccLiftChoicesOption_reversed]

/-- The saved representative is no longer than the archive from which it is selected. -/
theorem steinerUnarySccLiftRepresentative_length_le_archive {n : ℕ} (records : List (SccLiftChoicesRecord n))
    (key : SccLiftChoicesArc n) :
    (encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key records)).length ≤
      (encodeSteinerUnarySccLiftArchive records).length := by
  unfold steinerUnarySccLiftRepresentative
  cases found : least? (steinerUnarySccLiftCandidates key records) with
  | none => simp [encodeSteinerUnarySccLiftBest]
  | some least =>
    have present : least ∈ steinerUnarySccLiftCandidates key records := least?_mem found
    simp only [steinerUnarySccLiftCandidates,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at present
    obtain ⟨row,⟨inside,_⟩,identity⟩ := present
    have original : row.1 = ofLex least := congrArg ofLex identity
    have recordIn : [row].Sublist records := List.singleton_sublist.mpr inside
    have wordIn : (encodeSteinerUnarySccProjectionRecords [row]).Sublist (encodeSteinerUnarySccProjectionRecords records) :=
      recordIn.flatMap fun (a,p) => encodeSteinerUnaryCutRowStream [a]++encodeSteinerUnaryCutRowStream [p]
    change ((encodeSteinerUnaryCutRowStream [ofLex least]).reverse).length ≤ _
    rw [← original,List.length_reverse,encodeSteinerUnarySccLiftArchive,List.length_reverse]
    apply le_trans _ wordIn.length_le
    simp only [encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
    omega

end OnlineReachabilityPreservers
