import OnlineReachabilityPreservers.SteinerUnarySccCondensationMachine

/-! Read the SCC crossing archive in reverse to recover the source representative. -/

namespace OnlineReachabilityPreservers

private abbrev SccLiftChoiceArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftChoiceRecord (n : ℕ) := SccLiftChoiceArc n × SccLiftChoiceArc n

/-- These are the original arcs whose projected pair matches the query. -/
def steinerUnarySccLiftCandidates {n : ℕ} (key : SccLiftChoiceArc n) (records : List (SccLiftChoiceRecord n)) :
    Finset (Lex (SccLiftChoiceArc n)) :=
  ((records.filter (fun row => decide (row.2=key))).map (fun row => toLex row.1)).toFinset

/-- The exact lexicographically least original arc, when the query has a representative. -/
def steinerUnarySccLiftRepresentative {n : ℕ} (key : SccLiftChoiceArc n)
    (records : List (SccLiftChoiceRecord n)) : Option (SccLiftChoiceArc n) :=
  (least? (steinerUnarySccLiftCandidates key records)).map ofLex

/-- The reverse fold updates the representative only on an exact projected match. -/
def steinerUnarySccLiftChoose {n : ℕ} (key : SccLiftChoiceArc n) (row : SccLiftChoiceRecord n)
    (previous : Option (SccLiftChoiceArc n)) : Option (SccLiftChoiceArc n) :=
  if row.2=key then
    some (previous.elim row.1 (fun old => if toLex row.1 < toLex old then row.1 else old))
  else previous

private theorem sccLiftChoiceLeastGiven {A : Type*} [LinearOrder A] (set : Finset A) (candidate : A)
    (member : candidate ∈ set) (lowest : ∀ other ∈ set, candidate ≤ other) : least? set = some candidate := by
  obtain ⟨other,h⟩ := least?_some (show set.Nonempty from ⟨candidate,member⟩)
  rw [h,le_antisymm (least?_le h member) (lowest other (least?_mem h))]

private theorem sccLiftChoiceLeastInsert {A : Type*} [LinearOrder A] (set : Finset A) (candidate : A) :
    least? (insert candidate set) = some ((least? set).elim candidate (min candidate)) := by
  cases known : least? set with
  | none =>
    rw [least?_eq_none.mp known]
    simp [least?]
  | some previous =>
    change least? (insert candidate set) = some (min candidate previous)
    apply sccLiftChoiceLeastGiven
    · by_cases earlier : candidate ≤ previous
      · rw [min_eq_left earlier]
        exact Finset.mem_insert_self _ _
      · rw [min_eq_right (le_of_not_ge earlier)]
        exact Finset.mem_insert_of_mem (least?_mem known)
    · intro other inside
      rcases Finset.mem_insert.mp inside with rfl | inSet
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (least?_le known inSet)

private theorem sccLiftChoiceConsSet {n : ℕ} (key : SccLiftChoiceArc n) (row : SccLiftChoiceRecord n)
    (records : List (SccLiftChoiceRecord n)) :
    steinerUnarySccLiftCandidates key (row::records) =
      if row.2=key then insert (toLex row.1) (steinerUnarySccLiftCandidates key records)
      else steinerUnarySccLiftCandidates key records := by
  by_cases same : row.2=key <;> simp [steinerUnarySccLiftCandidates,same]

/-- On one earlier record, the same update extends the exact representative of the later records. -/
theorem steinerUnarySccLiftRepresentative_cons {n : ℕ} (key : SccLiftChoiceArc n) (row : SccLiftChoiceRecord n)
    (records : List (SccLiftChoiceRecord n)) :
    steinerUnarySccLiftRepresentative key (row::records) =
      steinerUnarySccLiftChoose key row (steinerUnarySccLiftRepresentative key records) := by
  unfold steinerUnarySccLiftRepresentative steinerUnarySccLiftChoose
  rw [sccLiftChoiceConsSet]
  by_cases same : row.2=key
  · simp only [same,ite_true,sccLiftChoiceLeastInsert]
    cases h : least? (steinerUnarySccLiftCandidates key records) with
    | none => rfl
    | some previous =>
      change some (ofLex (min (toLex row.1) previous)) =
        some (if toLex row.1 < previous then row.1 else ofLex previous)
      by_cases earlier : toLex row.1 < previous
      · rw [min_eq_left (le_of_lt earlier),ite_eq_left earlier]
        rfl
      · rw [min_eq_right (le_of_not_gt earlier),ite_eq_right earlier]
  · simp only [same,ite_false]

/-- For a directed crossing, the archive contains every original arc that can lift it. -/
theorem steinerUnarySccLiftCandidates_graph {n : ℕ} (graph : List (SccLiftChoiceArc n))
    (key : SccLiftChoiceArc n) (crossing : key.1 ≠ key.2) :
    steinerUnarySccLiftCandidates key (steinerUnarySccCondensationCrossings graph) =
      crossingCandidates graph.toFinset key := by
  ext candidate
  simp only [steinerUnarySccLiftCandidates,steinerUnarySccCondensationCrossings,steinerUnarySccCrossingRecords,
    steinerUnarySccProjectionRecords,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,
    crossingCandidates,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨row,⟨⟨⟨arc,inside,rfl⟩,_⟩,same⟩,rfl⟩
    exact ⟨arc,⟨inside,same⟩,rfl⟩
  · rintro ⟨arc,⟨inside,same⟩,rfl⟩
    have different : (projectDemand graph.toFinset arc).1 ≠ (projectDemand graph.toFinset arc).2 := by rw [same]; exact crossing
    exact ⟨(arc,projectDemand graph.toFinset arc),⟨⟨⟨arc,inside,rfl⟩,different⟩,same⟩,rfl⟩

/-- The chosen representative agrees with the source lift for every selected crossing. -/
theorem steinerUnarySccLiftRepresentative_exact {n : ℕ} (graph : List (SccLiftChoiceArc n))
    (key : SccLiftChoiceArc n) (crossing : key.1 ≠ key.2) :
    (steinerUnarySccLiftRepresentative key (steinerUnarySccCondensationCrossings graph)).toList.toFinset =
      liftOne graph.toFinset key := by
  unfold steinerUnarySccLiftRepresentative liftOne
  rw [steinerUnarySccLiftCandidates_graph graph key crossing]
  cases least? (crossingCandidates graph.toFinset key) <;> rfl

/-- A left-to-right scan of the reversed archive finds the exact representative. -/
theorem steinerUnarySccLiftRepresentative_reverse_fold {n : ℕ} (key : SccLiftChoiceArc n)
    (records : List (SccLiftChoiceRecord n)) :
    records.reverse.foldl (fun previous row => steinerUnarySccLiftChoose key row previous) none =
      steinerUnarySccLiftRepresentative key records := by
  induction records with
  | nil => simp [steinerUnarySccLiftRepresentative,steinerUnarySccLiftCandidates,least?]
  | cons row later known =>
    rw [List.reverse_cons,List.foldl_append,known,steinerUnarySccLiftRepresentative_cons]
    rfl

end OnlineReachabilityPreservers
