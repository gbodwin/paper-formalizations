import DirectedFlowCutGap.MinimalInventoryCuts

/-! Check proper subsets by reached scans of the candidate cut lists.
The ledger counts element equality tests, subset decisions and branch visits. -/
namespace DirectedFlowCutGap.MeasuredMinimalInventoryCuts

def contains {E : Type} [DecidableEq E] (target : E) : List E → Bool × Nat
  | [] => (false,0)
  | first::rest =>
    if target = first then (true,1)
    else
      let later := contains target rest
      (later.1,later.2+1)

theorem contains_spec {E : Type} [DecidableEq E] (target : E) (entries : List E) :
    ((contains target entries).1 = true ↔ target ∈ entries) ∧
      (contains target entries).2 ≤ entries.length := by
  induction entries with
  | nil => simp [contains]
  | cons first rest ih =>
    by_cases found : target = first
    · simp [contains,found]
    · simp only [contains,found,ite_false,List.mem_cons,false_or,List.length_cons]
      exact ⟨ih.1,Nat.add_le_add_right ih.2 _⟩

def included {E : Type} [DecidableEq E] (larger : List E) : List E → Bool × Nat
  | [] => (true,0)
  | first::rest =>
    let one := contains first larger
    if one.1 then
      let further := included larger rest
      (further.1,one.2+1+further.2)
    else (false,one.2+1)

theorem included_spec {E : Type} [DecidableEq E] (larger smaller : List E) :
    ((included larger smaller).1 = true ↔ smaller ⊆ larger) ∧
      (included larger smaller).2 ≤ smaller.length*(larger.length+1) := by
  induction smaller with
  | nil => simp [included]
  | cons first rest ih =>
    have scan := contains_spec first larger
    by_cases found : (contains first larger).1 = true
    · simp only [included,found,ite_true,List.length_cons,Nat.add_mul,one_mul]
      refine ⟨ih.1.trans ?_,?_⟩
      · constructor
        · intro tail e member
          rcases List.mem_cons.mp member with rfl | listed
          · exact scan.1.mp found
          · exact tail listed
        · exact fun whole _ member => whole (List.mem_cons_of_mem _ member)
      · omega
    · have declined := Bool.eq_false_iff.mpr found
      simp only [included,declined,Bool.false_eq_true,ite_false,List.length_cons,Nat.add_mul,one_mul]
      refine ⟨⟨False.elim,fun whole => found (scan.1.mpr (whole List.mem_cons_self))⟩,?_⟩
      omega

def proper {E : Type} [DecidableEq E] (smaller larger : List E) : Bool × Nat :=
  let checked := included larger smaller
  (checked.1 && decide (smaller.length < larger.length),checked.2+smaller.length+larger.length+1)

theorem proper_spec {E : Type} [DecidableEq E] (smaller larger : List E)
    (distinctSmall : smaller.Nodup) (distinctLarge : larger.Nodup) :
    ((proper smaller larger).1 = true ↔ smaller.toFinset ⊂ larger.toFinset) ∧
      (proper smaller larger).2 ≤ smaller.length*(larger.length+1)+smaller.length+larger.length+1 := by
  have scan := included_spec larger smaller
  have subset : smaller ⊆ larger ↔ smaller.toFinset ⊆ larger.toFinset := by
    simp only [List.subset_def,Finset.subset_iff,List.mem_toFinset]
  constructor
  · simp only [proper,Bool.and_eq_true,decide_eq_true_eq,scan.1,subset,← List.toFinset_card_of_nodup distinctSmall,
      ← List.toFinset_card_of_nodup distinctLarge]
    exact ⟨fun found => (Finset.ssubset_iff_subset_ne).mpr ⟨found.1,fun equal => by rw [equal] at found; omega⟩,
      fun found => ⟨(Finset.ssubset_iff_subset_ne.mp found).1,Finset.card_lt_card found⟩⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right scan.2 _) _) 1

def undominated {E : Type} [DecidableEq E] (target : List E) : List (List E) → Bool × Nat
  | [] => (true,0)
  | first::rest =>
    let checked := proper first target
    if checked.1 then (false,checked.2+1)
    else
      let later := undominated target rest
      (later.1,checked.2+1+later.2)

theorem undominated_spec {E : Type} [DecidableEq E] {K : Nat} (target : List E) (choices : List (List E))
    (fit : target.length ≤ K) (distinctTarget : target.Nodup)
    (sizes : ∀ cut ∈ choices, cut.length ≤ K ∧ cut.Nodup) :
    ((undominated target choices).1 = true ↔ ∀ other ∈ choices, ¬ other.toFinset ⊂ target.toFinset) ∧
      (undominated target choices).2 ≤ choices.length*(K*(K+1)+2*K+2) := by
  induction choices with
  | nil => simp [undominated]
  | cons first rest ih =>
    have firstFit := sizes first List.mem_cons_self
    have current := proper_spec first target firstFit.2 distinctTarget
    have old := ih (fun cut member => sizes cut (List.mem_cons_of_mem _ member))
    have expansion := Nat.mul_le_mul firstFit.1 (Nat.add_le_add_right fit 1)
    have onePaid := current.2
    have paid : (proper first target).2 ≤ K*(K+1)+2*K+1 := by omega
    by_cases found : (proper first target).1 = true
    · simp only [undominated,found,ite_true,Bool.false_eq_true,List.length_cons,Nat.add_mul,one_mul]
      refine ⟨⟨False.elim,fun all => all first List.mem_cons_self (current.1.mp found)⟩,?_⟩
      omega
    · have miss := Bool.eq_false_iff.mpr found
      simp only [undominated,miss,Bool.false_eq_true,ite_false,List.length_cons,Nat.add_mul,one_mul]
      refine ⟨old.1.trans ?_,?_⟩
      · constructor
        · intro later other member
          rcases List.mem_cons.mp member with rfl | listed
          · exact fun dominated => found (current.1.mpr dominated)
          · exact later other listed
        · exact fun all other member => all other (List.mem_cons_of_mem _ member)
      · omega

def filterCandidates {E : Type} [DecidableEq E] (allChoices : List (List E)) : List (List E) → List (List E) × Nat
  | [] => ([],0)
  | cut::rest =>
    let checked := undominated cut allChoices
    let prior := filterCandidates allChoices rest
    (if checked.1 then cut::prior.1 else prior.1,checked.2+1+prior.2)

def keep {E : Type} [DecidableEq E] (choices : List (List E)) : List (List E) × Nat :=
  filterCandidates choices choices

theorem from_spec {E : Type} [DecidableEq E] {K : Nat} (choices selected : List (List E))
    (fits : ∀ X ∈ choices, X.length ≤ K ∧ X.Nodup)
    (selectedFits : ∀ X ∈ selected, X.length ≤ K ∧ X.Nodup) :
    (filterCandidates choices selected).1 = selected.filter (fun X => choices.all (fun Y => !decide (Y.toFinset ⊂ X.toFinset))) ∧
      (filterCandidates choices selected).2 ≤ selected.length*(choices.length*(K*(K+1)+2*K+2)+1) := by
  induction selected with
  | nil => simp [filterCandidates]
  | cons cut rest ih =>
    have cutFit := selectedFits cut List.mem_cons_self
    have current := undominated_spec cut choices cutFit.1 cutFit.2 fits
    have later := ih (fun X listed => selectedFits X (List.mem_cons_of_mem _ listed))
    have decision : (undominated cut choices).1 = (choices.all fun smaller => !decide (smaller.toFinset ⊂ cut.toFinset)) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] using current.1
    refine ⟨?_,?_⟩
    · simp only [filterCandidates,List.filter_cons,decision,later.1]
    · simp only [filterCandidates,List.length_cons,Nat.add_mul,one_mul]
      omega

theorem keep_spec {E : Type} [DecidableEq E] {K : Nat} (choices : List (List E))
    (sizes : ∀ cut ∈ choices, cut.length ≤ K ∧ cut.Nodup) :
    (keep choices).1.map List.toFinset = MinimalInventoryCuts.keep (choices.map List.toFinset) ∧
      (keep choices).2 ≤ choices.length*(choices.length*(K*(K+1)+2*K+2)+1) := by
  obtain ⟨value,fee⟩ := from_spec choices choices sizes sizes
  refine ⟨?_,fee⟩
  change (filterCandidates choices choices).1.map List.toFinset = _
  rw [value]
  simp only [MinimalInventoryCuts.keep,List.filter_map,List.all_map,Function.comp_def]


end DirectedFlowCutGap.MeasuredMinimalInventoryCuts
