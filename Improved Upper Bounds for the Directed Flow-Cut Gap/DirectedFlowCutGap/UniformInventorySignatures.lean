import DirectedFlowCutGap.RationalShortUniformSearch

/-! Keep one ordered family for each reachable vector of marginal counts.
The score of a fixed-length family depends only on these counts. -/
namespace DirectedFlowCutGap.UniformInventorySignatures

open scoped BigOperators

def signature {C : Type} {k : Nat} (present : C → Fin k → Bool) (family : List C) : Vector Nat k :=
  Vector.ofFn fun i => family.countP (fun cut => present cut i)

private def keys {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C)) :
    List (Vector Nat k) := (families.map (signature present)).dedup

private def compress {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C)) : List (List C) :=
  let rows := families.map fun L => (signature present L,L)
  let columns := (rows.map Prod.fst).dedup
  columns.filterMap fun column => (rows.find? fun row => decide (row.1 = column)).map Prod.snd

private theorem compress_subset {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C)) :
    compress present families ⊆ families := by
  intro L member
  obtain ⟨_,_,found⟩ := List.mem_filterMap.mp member
  obtain ⟨row,observed,output⟩ := Option.map_eq_some_iff.mp found
  have stored := List.mem_of_find?_eq_some observed
  obtain ⟨R,listed,same⟩ := List.mem_map.mp stored
  simpa only [← output,← same,Prod.snd] using listed

private theorem compress_cover {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C))
    {L : List C} (member : L ∈ families) :
    ∃ chosen ∈ compress present families, signature present chosen = signature present L := by
  let column := signature present L
  let rows := families.map fun R => (signature present R,R)
  let find := rows.find? fun row => decide (row.1 = column)
  have original : (column,L) ∈ rows := List.mem_map.mpr ⟨L,member,rfl⟩
  have someFound : find.isSome := List.find?_isSome.mpr ⟨(column,L),original,decide_eq_true rfl⟩
  obtain ⟨row,found⟩ := Option.isSome_iff_exists.mp someFound
  have hasKey : column ∈ (rows.map Prod.fst).dedup := List.mem_dedup.mpr (List.mem_map.mpr ⟨_,original,rfl⟩)
  have same : row.1 = column := by
    exact of_decide_eq_true (List.find?_some (p := fun (R : Vector Nat k × List C) => decide (R.1 = column)) found)
  have stored : row ∈ rows := List.mem_of_find?_eq_some found
  obtain ⟨R,_,rfl⟩ := List.mem_map.mp stored
  have read : find.map Prod.snd = some R := by
    rw [found]
    rfl
  exact ⟨R,List.mem_filterMap.mpr ⟨column,hasKey,read⟩,same⟩

private theorem compress_length {C : Type} {k : Nat} (present : C → Fin k → Bool) (families : List (List C)) :
    (compress present families).length ≤ (keys present families).length := by
  simp only [compress,keys,List.map_map,Function.comp_def]
  exact List.length_filterMap_le _ _

private theorem signature_cons {C : Type} {k : Nat} (present : C → Fin k → Bool) (cut : C)
    {L R : List C} (same : signature present L = signature present R) :
    signature present (cut::L) = signature present (cut::R) := by
  apply Vector.ext
  intro i fits
  have count := congrArg (fun v : Vector Nat k => v[i]) same
  simp only [signature,Vector.getElem_ofFn] at count ⊢
  simp only [List.countP_cons,count]

def states {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) : Nat → List (List C)
  | 0 => [[]]
  | t+1 =>
    let previous := states present choices t
    compress present (choices.flatMap fun cut => previous.map (List.cons cut))

theorem states_sound {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C)
    (T : Nat) {L : List C} (member : L ∈ states present choices T) : L.length = T ∧ ∀ x ∈ L, x ∈ choices := by
  induction T generalizing L with
  | zero =>
    have empty : L = [] := List.mem_singleton.mp member
    simp [empty]
  | succ t ih =>
    have expanded := compress_subset present (choices.flatMap fun cut => (states present choices t).map (List.cons cut)) member
    obtain ⟨cut,listed,remaining⟩ := List.mem_flatMap.mp expanded
    obtain ⟨tail,inStates,rfl⟩ := List.mem_map.mp remaining
    obtain ⟨length,admitted⟩ := ih inStates
    exact ⟨by simp [length],fun x member => (List.mem_cons.mp member).elim (fun same => same.symm ▸ listed) (admitted x)⟩

theorem states_cover {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C)
    {T : Nat} {L : List C} (length : L.length = T) (admitted : ∀ x ∈ L, x ∈ choices) :
    ∃ R ∈ states present choices T, signature present R = signature present L := by
  induction T generalizing L with
  | zero =>
    rw [List.length_eq_zero_iff.mp length]
    exact ⟨[],List.mem_singleton_self _,rfl⟩
  | succ t ih =>
    cases L with
    | nil => simp at length
    | cons head tail =>
      have lt : tail.length = t := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using length
      have available := admitted head (by simp)
      obtain ⟨R,member,same⟩ := ih lt (fun x inTail => admitted x (List.mem_cons_of_mem _ inTail))
      have expanded : head::R ∈ choices.flatMap (fun cut => (states present choices t).map (List.cons cut)) :=
        List.mem_flatMap.mpr ⟨head,available,List.mem_map.mpr ⟨R,member,rfl⟩⟩
      obtain ⟨chosen,found,columns⟩ := compress_cover present _ expanded
      exact ⟨chosen,found,columns.trans (signature_cons present head same)⟩

private theorem keys_length_le {C : Type} {k t : Nat} (present : C → Fin k → Bool)
    (families : List (List C)) (bounded : ∀ L ∈ families, L.length ≤ t) :
    (keys present families).length ≤ (t+1)^k := by
  classical
  let K := (keys present families).toFinset
  have fit (v : K) (i : Fin k) : (v.val)[i.val] < t+1 := by
    obtain ⟨L,member,same⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp v.property))
    have count := (List.countP_le_length (l := L) (p := fun cut => present cut i)).trans (bounded L member)
    apply Nat.lt_succ_iff.mpr
    simpa only [← same,signature,Vector.getElem_ofFn] using count
  let embed (v : K) (i : Fin k) : Fin (t+1) := ⟨v.val[i.val],fit v i⟩
  have injective : Function.Injective embed := by
    intro v y same
    apply Subtype.ext
    apply Vector.ext
    intro i fits
    exact congrArg Fin.val (congrFun same ⟨i,fits⟩)
  have count := Fintype.card_le_of_injective embed injective
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at count
  simpa only [K,keys,List.toFinset_card_of_nodup (List.nodup_dedup _)] using count

theorem states_length_le {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    (states present choices T).length ≤ (T+1)^k := by
  cases T with
  | zero => simp [states]
  | succ t =>
    let expanded := choices.flatMap fun cut => (states present choices t).map (List.cons cut)
    have lengths (L : List C) (member : L ∈ expanded) : L.length ≤ t+1 := by
      obtain ⟨cut,_,mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨R,found,rfl⟩ := List.mem_map.mp mapped
      simp only [List.length_cons,(states_sound present choices t found).1,le_refl]
    exact (compress_length present expanded).trans (keys_length_le present expanded lengths)

/-- Count the candidate extensions before deduplication over all rounds. -/
def extensionCount {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) : Nat :=
  ∑ t ∈ Finset.range T, (choices.flatMap fun cut => (states present choices t).map (List.cons cut)).length

theorem extensionCount_le {C : Type} {k : Nat} (present : C → Fin k → Bool) (choices : List C) (T : Nat) :
    extensionCount present choices T ≤ T*choices.length*T^k := by
  have each (t : Nat) (member : t ∈ Finset.range T) :
      (choices.flatMap fun cut => (states present choices t).map (List.cons cut)).length ≤ choices.length*T^k := by
    have reach : (states present choices t).length ≤ T^k :=
      (states_length_le present choices t).trans
        (Nat.pow_le_pow_left (Nat.succ_le_iff.mpr (Finset.mem_range.mp member)) _)
    calc
      _ = choices.length*(states present choices t).length := by simp [List.length_flatMap]
      _ ≤ _ := Nat.mul_le_mul_left _ reach
  calc
    _ ≤ ∑ _ ∈ Finset.range T, choices.length*T^k := Finset.sum_le_sum each
    _ = _ := by simp [Nat.mul_assoc]

def minimize {C B : Type} {k : Nat} [LE B] [DecidableLE B] (present : C → Fin k → Bool)
    (choices : List C) (T : Nat) (score : List C → B) : Option (List C) :=
  (states present choices T).minOn? score

theorem minimize_spec {C B : Type} {k : Nat} [LinearOrder B] (present : C → Fin k → Bool)
    (choices : List C) {T : Nat} (score : List C → B)
    (sameScore : ∀ L R, L ∈ states present choices T → R.length = T → (∀ x ∈ R, x ∈ choices) →
      signature present L = signature present R → score L = score R)
    {R : List C} (length : R.length = T) (admitted : ∀ x ∈ R, x ∈ choices) :
    ∃ L, minimize present choices T score = some L ∧ L.length = T ∧ (∀ x ∈ L, x ∈ choices) ∧ score L ≤ score R := by
  obtain ⟨chosen,member,same⟩ := states_cover present choices length admitted
  obtain ⟨L,found⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := score) member)
  have valid := states_sound present choices T (List.minOn?_mem found)
  have bounds : score L ≤ score chosen := by
    rw [← List.minOn_eq_of_minOn?_eq_some found]
    exact List.apply_minOn_le_of_mem member
  exact ⟨L,found,valid.1,valid.2,bounds.trans_eq (sameScore chosen R member length admitted same)⟩

end DirectedFlowCutGap.UniformInventorySignatures
