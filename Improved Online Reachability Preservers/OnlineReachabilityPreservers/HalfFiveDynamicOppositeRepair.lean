import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair

/-! Count surviving shared labels on opposite row pairs as incidences are erased. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical

noncomputable section DynamicPotential

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
local notation "Before" => SourceAudit.BeforeIn

private abbrev Cell (p : ℕ) (V : Type*) := Fin p × V
private abbrev Pair (p : ℕ) := Fin p × Fin p

private def originalCommon (rows : Fin p → List V) (a : Pair p) : Finset V :=
  (rows a.1).toFinset ∩ (rows a.2).toFinset

private def survivingCommon (rows : Fin p → List V) (kept : Finset (Cell p V)) (a : Pair p) : Finset V :=
  (originalCommon rows a).filter fun x => (a.1,x) ∈ kept ∧ (a.2,x) ∈ kept

private def survivingOppositePotential (rows : Fin p → List V) (kept : Finset (Cell p V)) : ℕ :=
  ∑ a ∈ orderedOppositePairs rows, ((survivingCommon rows kept a).card - 1)

private def survivingOppositeDegree (rows : Fin p → List V) (kept : Finset (Cell p V)) (c : Cell p V) : ℕ :=
  ((orderedOppositePairs rows).filter fun a =>
    2 ≤ (survivingCommon rows kept a).card ∧
      (c.1 = a.1 ∨ c.1 = a.2) ∧ c.2 ∈ survivingCommon rows kept a).card

omit [Fintype V] in
private theorem survivingCommon_erase (rows : Fin p → List V) (kept : Finset (Cell p V)) (c : Cell p V)
    (a : Pair p) :
    survivingCommon rows (kept.erase c) a =
      if c.1 = a.1 ∨ c.1 = a.2 then (survivingCommon rows kept a).erase c.2 else survivingCommon rows kept a := by
  obtain ⟨i,v⟩ := c
  ext x
  by_cases row : i = a.1 ∨ i = a.2
  · rw [ite_eq_left row]
    rcases row with same | same <;> simp [survivingCommon,same] <;> tauto
  · rw [ite_eq_right row]
    have notFirst : a.1 ≠ i := fun e => row (Or.inl e.symm)
    have notSecond : a.2 ≠ i := fun e => row (Or.inr e.symm)
    simp [survivingCommon,notFirst,notSecond]

omit [Fintype V] in
private theorem survivingOppositePotential_erase_cell (rows : Fin p → List V)
    (kept : Finset (Cell p V)) (c : Cell p V) :
    survivingOppositePotential rows (kept.erase c) + survivingOppositeDegree rows kept c =
      survivingOppositePotential rows kept := by
  rw [survivingOppositePotential,survivingOppositeDegree,survivingOppositePotential,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [survivingCommon_erase]
  by_cases row : c.1 = a.1 ∨ c.1 = a.2
  · rw [ite_eq_left row]
    by_cases on : c.2 ∈ survivingCommon rows kept a
    · rw [card_erase_of_mem on]
      simp only [row,on,and_true]
      split <;> omega
    · simp [row,on]
  · simp [row]

private theorem exists_subset_with_small_opposite_degree (rows : Fin p → List V)
    (kept : Finset (Cell p V)) (threshold : ℕ) :
    ∃ selected ⊆ kept, (∀ c ∈ selected, survivingOppositeDegree rows selected c < threshold) ∧
      threshold*(kept.card - selected.card) + survivingOppositePotential rows selected ≤
        survivingOppositePotential rows kept := by
  induction kept using Finset.strongInduction with
  | H kept recurse =>
    by_cases low : ∀ c ∈ kept, survivingOppositeDegree rows kept c < threshold
    · exact ⟨kept,Subset.rfl,low,by simp⟩
    · push Not at low
      obtain ⟨c,on,degree⟩ := low
      obtain ⟨selected,sub,small,charged⟩ := recurse (kept.erase c) (erase_ssubset on)
      have cardLe := card_le_card sub
      have erased := card_erase_of_mem on
      have positive := card_pos.mpr ⟨c,on⟩
      have decrease := survivingOppositePotential_erase_cell rows kept c
      refine ⟨selected,sub.trans (erase_subset ..),small,?_⟩
      have gap : kept.card - selected.card = (kept.erase c).card - selected.card + 1 := by omega
      rw [gap,Nat.mul_add,Nat.mul_one]
      omega

private def activeOppositePairs (rows : Fin p → List V) (kept : Finset (Cell p V)) : Finset (Pair p) :=
  (orderedOppositePairs rows).filter fun a => 2 ≤ (survivingCommon rows kept a).card

private def activePairCells (rows : Fin p → List V) (kept : Finset (Cell p V)) (a : Pair p) :
    Finset (Cell p V) := ({a.1,a.2} : Finset (Fin p)).product (survivingCommon rows kept a)

omit [Fintype V] in
private theorem activePairCells_subset (rows : Fin p → List V) (kept : Finset (Cell p V)) (a : Pair p) :
    activePairCells rows kept a ⊆ kept := by
  rintro ⟨i,x⟩ on
  obtain ⟨row,label⟩ := mem_product.mp on
  have cell := (mem_filter.mp label).2
  rcases (mem_insert.mp row).imp_right mem_singleton.mp with rfl | rfl
  · exact cell.1
  · exact cell.2

omit [Fintype V] in
private theorem sum_survivingOppositeDegree (rows : Fin p → List V) (kept : Finset (Cell p V)) :
    (∑ c ∈ kept, survivingOppositeDegree rows kept c) =
      2*(∑ a ∈ activeOppositePairs rows kept, (survivingCommon rows kept a).card) := by
  have byCell (c : Cell p V) : survivingOppositeDegree rows kept c =
      ∑ a ∈ activeOppositePairs rows kept, if c ∈ activePairCells rows kept a then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    apply congrArg card
    ext a
    constructor
    · intro on
      obtain ⟨old,wide,row,label⟩ := mem_filter.mp on
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨old,wide⟩,mem_product.mpr ⟨?_,label⟩⟩
      exact mem_insert.mpr (row.imp_right mem_singleton.mpr)
    · intro on
      obtain ⟨inPairs,inCells⟩ := mem_filter.mp on
      obtain ⟨old,wide⟩ := mem_filter.mp inPairs
      obtain ⟨row,label⟩ := mem_product.mp inCells
      exact mem_filter.mpr ⟨old,wide,(mem_insert.mp row).imp_right mem_singleton.mp,label⟩
  have byPair {a : Pair p} (on : a ∈ activeOppositePairs rows kept) :
      (∑ c ∈ kept, if c ∈ activePairCells rows kept a then 1 else 0) =
        2*(survivingCommon rows kept a).card := by
    have original := (mem_filter.mp on).1
    obtain ⟨_,early,_⟩ := mem_orderedOppositePairs.mp original
    have select : kept.filter (fun c => c ∈ activePairCells rows kept a) = activePairCells rows kept a := by
      ext c
      exact mem_filter.trans ⟨And.right,fun hc => ⟨activePairCells_subset rows kept a hc,hc⟩⟩
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one,select]
    simp [activePairCells,early.ne]
  calc
    _ = ∑ c ∈ kept, ∑ a ∈ activeOppositePairs rows kept, if c ∈ activePairCells rows kept a then 1 else 0 :=
      sum_congr rfl fun c _ => byCell c
    _ = ∑ a ∈ activeOppositePairs rows kept, 2*(survivingCommon rows kept a).card := by
      rw [sum_comm]
      exact sum_congr rfl fun a on => byPair on
    _ = _ := (mul_sum ..).symm

omit [Fintype V] in
private theorem active_common_mass_le_cells (rows : Fin p → List V) (kept : Finset (Cell p V))
    (small : ∀ c ∈ kept, survivingOppositeDegree rows kept c < 3) :
    (∑ a ∈ activeOppositePairs rows kept, (survivingCommon rows kept a).card) ≤ kept.card := by
  have twice := sum_survivingOppositeDegree rows kept
  have count : (∑ c ∈ kept, survivingOppositeDegree rows kept c) ≤ 2*kept.card := by
    calc
      _ ≤ ∑ _ ∈ kept, 2 := sum_le_sum fun c on => Nat.le_of_lt_succ (small c on)
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  omega

omit [Fintype V] in
private theorem survivingOppositePotential_eq_active_sum (rows : Fin p → List V) (kept : Finset (Cell p V)) :
    survivingOppositePotential rows kept =
      ∑ a ∈ activeOppositePairs rows kept, ((survivingCommon rows kept a).card - 1) := by
  rw [activeOppositePairs,survivingOppositePotential,← sum_filter_add_sum_filter_not (p := fun a => 2 ≤ (survivingCommon rows kept a).card)]
  have empty : (∑ a ∈ (orderedOppositePairs rows).filter (fun a => ¬ 2 ≤ (survivingCommon rows kept a).card),
      ((survivingCommon rows kept a).card - 1)) = 0 := by
    apply sum_eq_zero
    intro a on
    have cap := (mem_filter.mp on).2
    omega
  rw [empty,add_zero]

omit [Fintype V] in
private theorem bounded_potential_at_degree_two (rows : Fin p → List V) (kept : Finset (Cell p V)) (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs rows, (originalCommon rows a).card ≤ r+1)
    (small : ∀ c ∈ kept, survivingOppositeDegree rows kept c < 3) :
    (r+1)*survivingOppositePotential rows kept ≤ r*kept.card := by
  have sumBound := active_common_mass_le_cells rows kept small
  rw [survivingOppositePotential_eq_active_sum,mul_sum]
  calc
    _ ≤ ∑ a ∈ activeOppositePairs rows kept, r*(survivingCommon rows kept a).card := by
      apply sum_le_sum
      intro a on
      have count : (survivingCommon rows kept a).card ≤ (originalCommon rows a).card := card_filter_le _ _
      have bound := count.trans (short a (mem_filter.mp on).1)
      rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,one_mul]
      omega
    _ = r*(∑ a ∈ activeOppositePairs rows kept, (survivingCommon rows kept a).card) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ sumBound


private theorem survivingOppositePotential_le_mass (rows : Fin p → List V) (kept : Finset (Cell p V))
    (free : HalfBridgeFree (Before rows) 3) :
    survivingOppositePotential rows kept ≤ ∑ i, (rows i).length := by
  calc
    _ ≤ ∑ a ∈ orderedOppositePairs rows, ((originalCommon rows a).card - 1) := by
      apply sum_le_sum
      intro a _
      exact Nat.sub_le_sub_right (card_filter_le _ _) _
    _ ≤ _ := orderedOppositePairs_sum_common_sub_one_le_mass rows free (by decide)

private theorem degree_filter_of_opposite {rows kept : Fin p → List V} {cells : Finset (Cell p V)}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (exactCells : pieceIncidences kept univ = cells) {i j : Fin p} {x : V}
    (opposite : OppositeAtVertex kept x i j) :
    (min i j,max i j) ∈ (orderedOppositePairs rows).filter (fun a =>
      2 ≤ (survivingCommon rows cells a).card ∧ (i = a.1 ∨ i = a.2) ∧ x ∈ survivingCommon rows cells a) := by
  let a : Pair p := (min i j,max i j)
  obtain ⟨y,pair⟩ := opposite
  have lift {i x y} (step : Before kept i x y) : Before rows i x y := listBefore_of_sublist (simple i) (sub i) step
  have live : x ∈ kept i ∧ x ∈ kept j ∧ y ∈ kept i ∧ y ∈ kept j ∧ x ≠ y := by
    rcases pair with ⟨f,b⟩ | ⟨f,b⟩
    · exact ⟨f.1,b.2.1,f.2.1,b.1,listBefore_ne f⟩
    · exact ⟨b.2.1,f.1,b.1,f.2.1,listBefore_ne f⟩
  have apart : i ≠ j := by
    intro eq
    subst j
    rcases pair with ⟨f,b⟩ | ⟨f,b⟩ <;> exact lt_asymm f.2.2 b.2.2
  have orig : OppositeAtVertex rows x i j :=
    ⟨y,pair.imp (fun h => ⟨lift h.1,lift h.2⟩) (fun h => ⟨lift h.1,lift h.2⟩)⟩
  have on : a ∈ orderedOppositePairs rows := by
    rcases lt_or_gt_of_ne apart with early | late
    · exact mem_orderedOppositePairs.mpr (by simpa only [a,min_eq_left early.le,max_eq_right early.le] using
        (show ∃ x, LaterOppositeAtVertex rows x i j from ⟨x,early,orig⟩))
    · exact mem_orderedOppositePairs.mpr (by simpa only [a,min_eq_right late.le,max_eq_left late.le] using
        (show ∃ x, LaterOppositeAtVertex rows x j i from ⟨x,late,orig.symm⟩))
  have survives {u : V} (hi : u ∈ kept i) (hj : u ∈ kept j) : u ∈ survivingCommon rows cells a := by
    have mem (r : Fin p) (h : u ∈ kept r) : (r,u) ∈ cells :=
      exactCells ▸ (mem_pieceIncidences.mpr ⟨mem_univ _,h⟩)
    have first : u ∈ (rows i).toFinset := List.mem_toFinset.mpr ((sub i).subset hi)
    have second : u ∈ (rows j).toFinset := List.mem_toFinset.mpr ((sub j).subset hj)
    apply mem_filter.mpr
    rcases le_total i j with early | late
    · exact ⟨mem_inter.mpr (by simpa only [a,min_eq_left early,max_eq_right early] using And.intro first second),
        by simpa only [a,min_eq_left early,max_eq_right early] using And.intro (mem i hi) (mem j hj)⟩
    · exact ⟨mem_inter.mpr (by simpa only [a,min_eq_right late,max_eq_left late] using And.intro second first),
        by simpa only [a,min_eq_right late,max_eq_left late] using And.intro (mem j hj) (mem i hi)⟩
  have xOn := survives live.1 live.2.1
  have yOn := survives live.2.2.1 live.2.2.2.1
  have couple : ({x,y} : Finset V) ⊆ survivingCommon rows cells a := by
    intro v own
    rcases (mem_insert.mp own).imp_right mem_singleton.mp with rfl | rfl
    · exact xOn
    · exact yOn
  refine mem_filter.mpr ⟨on,?_,?_,xOn⟩
  · simpa [live.2.2.2.2] using card_le_card couple
  · rcases le_total i j with early | late
    · exact Or.inl (min_eq_left early).symm
    · exact Or.inr (max_eq_left late).symm

private theorem exists_compatible_sublists_of_small_degree (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (cells : Finset (Cell p V)) (within : cells ⊆ pieceIncidences rows univ)
    (degree : ∀ c ∈ cells, survivingOppositeDegree rows cells c < 2) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (∑ i, (kept i).length) = cells.card := by
  let occupied := pieceIncidences rows univ
  let kept := erasePieceIncidences rows (occupied \ cells)
  have sub := erasePieceIncidences_sublist rows (occupied \ cells)
  have exactCells : pieceIncidences kept univ = cells := by
    ext a
    simp only [mem_pieceIncidences,mem_univ,true_and]
    change a.2 ∈ erasePieceIncidences rows (occupied \ cells) a.1 ↔ a ∈ cells
    rw [mem_erasePieceIncidences,mem_sdiff]
    constructor
    · rintro ⟨on,no⟩
      exact by_contra fun off => no ⟨mem_pieceIncidences.mpr ⟨mem_univ _,on⟩,off⟩
    · intro on
      exact ⟨(mem_pieceIncidences.mp (within on)).2,fun no => no.2 on⟩
  refine ⟨kept,sub,?_,?_⟩
  · intro x i j k first second
    have on : (i,x) ∈ cells := by
      rw [← exactCells]
      refine mem_pieceIncidences.mpr ⟨mem_univ _,?_⟩
      obtain ⟨_,⟨f,_⟩ | ⟨_,b⟩⟩ := first
      · exact f.1
      · exact b.2.1
    have equal := card_le_one_iff.mp (Nat.le_of_lt_succ (degree (i,x) on))
      (degree_filter_of_opposite simple sub exactCells first) (degree_filter_of_opposite simple sub exactCells second)
    have sameSum := congrArg (fun a : Pair p => a.1.val + a.2.val) equal
    have original (v : Fin p) : (min i v).val + (max i v).val = i.val + v.val := by
      rcases le_total i v with early | late
      · rw [min_eq_left early,max_eq_right early]
      · rw [min_eq_right late,max_eq_left late,Nat.add_comm]
    apply Fin.ext
    change (min i j).val + (max i j).val = (min i k).val + (max i k).val at sameSum
    rw [original,original] at sameSum
    omega
  · rw [← exactCells,pieceIncidences_card (fun i => (sub i).nodup (simple i))]

/-- For every simple half-three-free family, deleting incidences with
multiple opposite partners preserves at least half the original mass. -/
theorem exists_half_mass_partner_repair (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (∑ i, (rows i).length) ≤ 2*(∑ i, (kept i).length) := by
  let occupied := pieceIncidences rows univ
  obtain ⟨cells,within,degree,budget⟩ := exists_subset_with_small_opposite_degree rows occupied 2
  obtain ⟨kept,sub,unique,mass⟩ := exists_compatible_sublists_of_small_degree rows simple cells within degree
  refine ⟨kept,sub,unique,?_⟩
  have cardLe := card_le_card within
  have paid := survivingOppositePotential_le_mass rows occupied free
  have original : occupied.card = ∑ i, (rows i).length := pieceIncidences_card simple univ
  omega

/-- If opposite row pairs initially share at most `r+1` labels, the
two deletion stages retain at least `(r+2)/(2*r+3)` of the input. -/
theorem exists_partner_repair_of_bounded_opposite_pairs (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ r+1) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (r+2)*(∑ i, (rows i).length) ≤ (2*r+3)*(∑ i, (kept i).length) := by
  let occupied := pieceIncidences rows univ
  obtain ⟨middle,firstSub,firstDegree,firstBudget⟩ := exists_subset_with_small_opposite_degree rows occupied 3
  obtain ⟨cells,secondSub,secondDegree,secondBudget⟩ := exists_subset_with_small_opposite_degree rows middle 2
  obtain ⟨kept,sub,unique,mass⟩ := exists_compatible_sublists_of_small_degree rows simple cells
    (secondSub.trans firstSub) secondDegree
  refine ⟨kept,sub,unique,?_⟩
  let M := ∑ i, (rows i).length
  let a := occupied.card - middle.card
  let b := middle.card - cells.card
  have original : occupied.card = M := pieceIncidences_card simple univ
  have one := card_le_card firstSub
  have two := card_le_card secondSub
  have pot := survivingOppositePotential_le_mass rows occupied free
  have budget1 : 3*a + 2*b ≤ M := by omega
  have budget2 : r*a + 2*(r+1)*b ≤ r*M := by
    have middleBound := bounded_potential_at_degree_two rows middle r short firstDegree
    have twoB : 2*b ≤ survivingOppositePotential rows middle := by omega
    have charge : 2*(r+1)*b ≤ (r+1)*survivingOppositePotential rows middle := by
      calc
        _ = (r+1)*(2*b) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ twoB
    have count : a + middle.card = M := by omega
    calc
      _ ≤ r*a + r*middle.card := Nat.add_le_add_left (charge.trans middleBound) _
      _ = r*M := by rw [← Nat.mul_add,count]
  have factor : (r+2)*(3*a+2*b) + (r*a+2*(r+1)*b) = 2*(2*r+3)*(a+b) := by ring
  have ledger := Nat.add_le_add (Nat.mul_le_mul_left (r+2) budget1) budget2
  rw [factor] at ledger
  have total : (2*r+3)*(a+b) ≤ (r+1)*M := by
    have rhs : (r+2)*M + r*M = 2*((r+1)*M) := by ring
    rw [rhs,Nat.mul_assoc] at ledger
    omega
  have full : M = (∑ i, (kept i).length) + (a+b) := by omega
  change (r+2)*M ≤ _
  have times := congrArg ((2*r+3)* ·) full
  rw [Nat.mul_add] at times
  have split : (2*r+3)*M = (r+2)*M + (r+1)*M := by ring
  omega


/-- Total shared-label excess beyond two over opposite row pairs. -/
noncomputable def oppositePairOverlapExcess (rows : Fin p → List V) : ℕ :=
  ∑ a ∈ orderedOppositePairs rows, (((rows a.1).toFinset ∩ (rows a.2).toFinset).card - 2)

omit [Fintype V] in
private theorem potential_at_degree_two_le_cells_add_excess (rows : Fin p → List V)
    (kept : Finset (Cell p V)) (small : ∀ c ∈ kept, survivingOppositeDegree rows kept c < 3) :
    2*survivingOppositePotential rows kept ≤ kept.card + oppositePairOverlapExcess rows := by
  rw [survivingOppositePotential_eq_active_sum,mul_sum]
  calc
    _ ≤ ∑ a ∈ activeOppositePairs rows kept,
        ((survivingCommon rows kept a).card + ((originalCommon rows a).card - 2)) := by
      apply sum_le_sum
      intro a on
      have shared : (survivingCommon rows kept a).card ≤ (originalCommon rows a).card := card_filter_le _ _
      have wide := (mem_filter.mp on).2
      omega
    _ = (∑ a ∈ activeOppositePairs rows kept, (survivingCommon rows kept a).card) +
        ∑ a ∈ activeOppositePairs rows kept, ((originalCommon rows a).card - 2) := sum_add_distrib
    _ ≤ _ := Nat.add_le_add (active_common_mass_le_cells rows kept small)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

/-- The initial charge uses only actual opposite row pairs. Each pair
contributes one unit for every common label beyond its first. -/
noncomputable def oppositePairOverlapPotential (rows : Fin p → List V) : ℕ :=
  ∑ a ∈ orderedOppositePairs rows, ((originalCommon rows a).card - 1)

omit [Fintype V] in
private theorem survivingOppositePotential_le_initial (rows : Fin p → List V)
    (kept : Finset (Cell p V)) :
    survivingOppositePotential rows kept ≤ oppositePairOverlapPotential rows := by
  apply sum_le_sum
  intro a _
  exact Nat.sub_le_sub_right (card_filter_le _ _) _

/-- The initial charge leaves at least one unit of slack per nonempty row in a simple
half-three-free family. This compares the exact charge to the earlier row-count credit. -/
theorem oppositePairOverlapPotential_add_nonempty_le_mass (rows : Fin p → List V)
    (free : HalfBridgeFree (Before rows) 3) :
    oppositePairOverlapPotential rows + (∑ i, if rows i = [] then 0 else 1) ≤
      ∑ i, (rows i).length := by
  have tails := orderedOppositePairs_sum_common_sub_one_le_tail_mass rows free (by decide)
  change oppositePairOverlapPotential rows ≤ ∑ i, ((rows i).drop 1).length at tails
  have total : (∑ i, ((rows i).drop 1).length) + (∑ i, if rows i = [] then 0 else 1) =
      ∑ i, (rows i).length := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases rows i <;> simp
  omega

/-- Removing an incidence with at least two opposite partners
spends at least two units of the actual starting charge. -/
theorem exists_partner_repair_of_initial_potential (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 2*(∑ i, (rows i).length) ≤
        2*(∑ i, (kept i).length)+oppositePairOverlapPotential rows := by
  let occupied := pieceIncidences rows univ
  obtain ⟨cells,within,degree,budget⟩ := exists_subset_with_small_opposite_degree rows occupied 2
  obtain ⟨kept,sub,unique,mass⟩ := exists_compatible_sublists_of_small_degree rows simple cells within degree
  refine ⟨kept,sub,unique,?_⟩
  have cardLe := card_le_card within
  have paid := survivingOppositePotential_le_initial rows occupied
  have original : occupied.card = ∑ i, (rows i).length := pieceIncidences_card simple univ
  omega

/-- Use the actual starting charge in the overlap-excess repair. -/
theorem exists_partner_repair_with_overlap_excess_of_initial_potential (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      9*(∑ i, (rows i).length) ≤ 10*(∑ i, (kept i).length) +
        3*oppositePairOverlapPotential rows + oppositePairOverlapExcess rows := by
  let occupied := pieceIncidences rows univ
  obtain ⟨middle,firstSub,firstDegree,firstBudget⟩ := exists_subset_with_small_opposite_degree rows occupied 3
  obtain ⟨cells,secondSub,secondDegree,secondBudget⟩ := exists_subset_with_small_opposite_degree rows middle 2
  obtain ⟨kept,sub,unique,mass⟩ := exists_compatible_sublists_of_small_degree rows simple cells
    (secondSub.trans firstSub) secondDegree
  have original : occupied.card = ∑ i, (rows i).length := pieceIncidences_card simple univ
  have firstLe := card_le_card firstSub
  have secondLe := card_le_card secondSub
  have initial := survivingOppositePotential_le_initial rows occupied
  have intermediate := potential_at_degree_two_le_cells_add_excess rows middle firstDegree
  exact ⟨kept,sub,unique,by omega⟩


/-- Combine the actual starting charge with the bound on the second-stage potential. -/
theorem exists_bounded_partner_repair_of_initial_potential (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ r+1) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 3*(r+2)*(∑ i, (rows i).length) ≤
        2*(2*r+3)*(∑ i, (kept i).length)+(r+2)*oppositePairOverlapPotential rows := by
  let occupied := pieceIncidences rows univ
  obtain ⟨middle,firstSub,firstDegree,firstBudget⟩ := exists_subset_with_small_opposite_degree rows occupied 3
  obtain ⟨cells,secondSub,secondDegree,secondBudget⟩ := exists_subset_with_small_opposite_degree rows middle 2
  obtain ⟨kept,sub,unique,mass⟩ := exists_compatible_sublists_of_small_degree rows simple cells
    (secondSub.trans firstSub) secondDegree
  refine ⟨kept,sub,unique,?_⟩
  let M := ∑ i, (rows i).length
  let F := oppositePairOverlapPotential rows
  let a := occupied.card - middle.card
  let b := middle.card - cells.card
  have original : occupied.card = M := pieceIncidences_card simple univ
  have one := card_le_card firstSub
  have two := card_le_card secondSub
  have pot := survivingOppositePotential_le_initial rows occupied
  have budget1 : 3*a + 2*b ≤ F := by omega
  have budget2 : r*a + 2*(r+1)*b ≤ r*M := by
    have middleBound := bounded_potential_at_degree_two rows middle r short firstDegree
    have twoB : 2*b ≤ survivingOppositePotential rows middle := by omega
    have charge : 2*(r+1)*b ≤ (r+1)*survivingOppositePotential rows middle := by
      calc
        _ = (r+1)*(2*b) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ twoB
    have count : a + middle.card = M := by omega
    calc
      _ ≤ r*a + r*middle.card := Nat.add_le_add_left (charge.trans middleBound) _
      _ = r*M := by rw [← Nat.mul_add,count]
  have factor : (r+2)*(3*a+2*b) + (r*a+2*(r+1)*b) = 2*(2*r+3)*(a+b) := by ring
  have ledger := Nat.add_le_add (Nat.mul_le_mul_left (r+2) budget1) budget2
  rw [factor] at ledger
  have full : M = (∑ i, (kept i).length)+(a+b) := by omega
  have times := congrArg ((2*(2*r+3))* ·) full
  rw [Nat.mul_add (2*(2*r+3)) (∑ i, (kept i).length) (a+b)] at times
  have split : (2*(2*r+3))*M = (3*(r+2))*M+r*M := by ring
  change 3*(r+2)*M ≤ 2*(2*r+3)*(∑ i, (kept i).length)+(r+2)*F
  omega

/-- The dynamic repair keeps three fifths of the original mass minus
one tenth of the total overlap excess beyond two, with credit of three
tenths for each nonempty original row. -/
theorem exists_partner_repair_with_overlap_excess_and_nonempty_credit (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      6*(∑ i, (rows i).length) + 3*(∑ i, if rows i = [] then 0 else 1) ≤ 10*(∑ i, (kept i).length) + oppositePairOverlapExcess rows := by
  obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_with_overlap_excess_of_initial_potential rows simple
  have paid := oppositePairOverlapPotential_add_nonempty_le_mass rows free
  exact ⟨kept,sub,unique,by omega⟩

/-- The dynamic repair keeps three fifths of the original mass minus
one tenth of the total overlap excess beyond two. This uses the entire
sequence of surviving labels even for initially long overlaps. -/
theorem exists_partner_repair_with_overlap_excess (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      6*(∑ i, (rows i).length) ≤ 10*(∑ i, (kept i).length) + oppositePairOverlapExcess rows := by
  obtain ⟨kept,sub,unique,mass⟩ :=
    exists_partner_repair_with_overlap_excess_and_nonempty_credit rows simple free
  exact ⟨kept,sub,unique,(Nat.le_add_right _ _).trans mass⟩


/-- The half-mass repair also earns one extra half per nonempty row. -/
theorem exists_half_mass_partner_repair_with_nonempty_credit (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (∑ i, (rows i).length) + (∑ i, if rows i = [] then 0 else 1) ≤ 2*(∑ i, (kept i).length) := by
  obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_of_initial_potential rows simple
  have paid := oppositePairOverlapPotential_add_nonempty_le_mass rows free
  exact ⟨kept,sub,unique,by omega⟩

/-- The bounded-overlap repair earns additional credit for each nonempty row. -/
theorem exists_partner_repair_of_bounded_opposite_pairs_with_nonempty_credit (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) (r : ℕ)
    (short : ∀ a ∈ orderedOppositePairs rows, ((rows a.1).toFinset ∩ (rows a.2).toFinset).card ≤ r+1) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ (2*(r+2))*(∑ i, (rows i).length) + (r+2)*(∑ i, if rows i = [] then 0 else 1) ≤
        (2*(2*r+3))*(∑ i, (kept i).length) := by
  obtain ⟨kept,sub,unique,mass⟩ := exists_bounded_partner_repair_of_initial_potential rows simple r short
  let M := ∑ i, (rows i).length
  let T : ℕ := ∑ i, if rows i = [] then 0 else 1
  let F := oppositePairOverlapPotential rows
  have paid : F+T ≤ M := oppositePairOverlapPotential_add_nonempty_le_mass rows free
  have scaled := Nat.mul_le_mul_left (r+2) paid
  rw [Nat.mul_add (r+2) F T] at scaled
  have split : 3*(r+2)*M = 2*(r+2)*M+(r+2)*M := by ring
  change 3*(r+2)*M ≤ 2*(2*r+3)*(∑ i, (kept i).length)+(r+2)*F at mass
  rw [split] at mass
  exact ⟨kept,sub,unique,by change 2*(r+2)*M+(r+2)*T ≤ _; omega⟩

/-- Charge only the common labels beyond the chosen threshold on each
opposite pair. -/
noncomputable def oppositePairOverlapTail (rows : Fin p → List V) (threshold : ℕ) : ℕ :=
  ∑ a ∈ orderedOppositePairs rows, ((originalCommon rows a).card - threshold)

omit [Fintype V] in
private theorem potential_at_degree_two_le_cells_add_tail (rows : Fin p → List V)
    (kept : Finset (Cell p V)) (r : ℕ)
    (small : ∀ c ∈ kept, survivingOppositeDegree rows kept c < 3) :
    (r+1) * survivingOppositePotential rows kept ≤
      r * kept.card + oppositePairOverlapTail rows (r+1) := by
  rw [survivingOppositePotential_eq_active_sum, mul_sum]
  calc
    _ ≤ ∑ a ∈ activeOppositePairs rows kept,
        (r * (survivingCommon rows kept a).card + ((originalCommon rows a).card - (r+1))) := by
      apply sum_le_sum
      intro a on
      let t := (survivingCommon rows kept a).card
      let s := (originalCommon rows a).card
      have within : t ≤ s := card_filter_le _ _
      change (r+1) * (t-1) ≤ r*t + (s-(r+1))
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, one_mul]
      omega
    _ = r * (∑ a ∈ activeOppositePairs rows kept, (survivingCommon rows kept a).card) +
        ∑ a ∈ activeOppositePairs rows kept, ((originalCommon rows a).card - (r+1)) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (active_common_mass_le_cells rows kept small))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

/-- The bounded-overlap repair estimate degrades by one unit of charge
for each common label above `r+1`, keeping the exact initial potential. -/
theorem exists_partner_repair_of_overlap_tail_and_initial_potential
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup) (r : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(r+2)*(∑ i, (rows i).length) ≤ 2*(2*r+3)*(∑ i, (kept i).length) +
        (r+2)*oppositePairOverlapPotential rows + oppositePairOverlapTail rows (r+1) := by
  let occupied := pieceIncidences rows univ
  obtain ⟨middle, firstSub, firstDegree, firstBudget⟩ :=
    exists_subset_with_small_opposite_degree rows occupied 3
  obtain ⟨cells, secondSub, secondDegree, secondBudget⟩ :=
    exists_subset_with_small_opposite_degree rows middle 2
  obtain ⟨kept, sub, unique, mass⟩ := exists_compatible_sublists_of_small_degree rows simple cells
    (secondSub.trans firstSub) secondDegree
  let M := ∑ i, (rows i).length
  let a := occupied.card - middle.card
  let b := middle.card - cells.card
  have original : occupied.card = M := pieceIncidences_card simple univ
  have aLe := card_le_card firstSub
  have bLe := card_le_card secondSub
  have payFirst : 3*a + 2*b ≤ oppositePairOverlapPotential rows := by
    have initial := survivingOppositePotential_le_initial rows occupied
    omega
  have paySecond : r*a + 2*(r+1)*b ≤ r*M + oppositePairOverlapTail rows (r+1) := by
    have pay : 2*(r+1)*b ≤ (r+1) * survivingOppositePotential rows middle := by
      calc
        _ = (r+1)*(2*b) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have partition : a + middle.card = M := by omega
    calc
      _ ≤ r*a + (r*middle.card + oppositePairOverlapTail rows (r+1)) :=
        Nat.add_le_add_left (pay.trans (potential_at_degree_two_le_cells_add_tail rows middle r firstDegree)) _
      _ = _ := by rw [← Nat.add_assoc, ← Nat.mul_add, partition]
  have scale : (r+2)*(3*a+2*b) + (r*a+2*(r+1)*b) = 2*(2*r+3)*(a+b) := by ring
  have ledger := Nat.add_le_add (Nat.mul_le_mul_left (r+2) payFirst) paySecond
  rw [scale] at ledger
  have partition : M = (∑ i, (kept i).length) + (a+b) := by omega
  have total := congrArg (fun k => (2*(2*r+3))*k) partition
  rw [Nat.mul_add (2*(2*r+3)) (∑ i, (kept i).length) (a+b)] at total
  have scaleMass : 2*(2*r+3)*M = 3*(r+2)*M + r*M := by ring
  rw [scaleMass] at total
  exact ⟨kept, sub, unique, by
    change 3*(r+2)*M ≤ 2*(2*r+3)*(∑ i, (kept i).length) +
      (r+2)*oppositePairOverlapPotential rows + oppositePairOverlapTail rows (r+1)
    omega⟩

/-- Each nonempty row contributes credit in addition to the thresholded
overlap charge. -/
theorem exists_partner_repair_of_overlap_tail_with_nonempty_credit
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3) (r : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      2*(r+2)*(∑ i, (rows i).length) + (r+2)*(∑ i, if rows i = [] then 0 else 1) ≤
        2*(2*r+3)*(∑ i, (kept i).length) + oppositePairOverlapTail rows (r+1) := by
  obtain ⟨kept, sub, unique, paid⟩ :=
    exists_partner_repair_of_overlap_tail_and_initial_potential rows simple r
  let M := ∑ i, (rows i).length
  let T : ℕ := ∑ i, if rows i = [] then 0 else 1
  have initial : oppositePairOverlapPotential rows + T ≤ M :=
    oppositePairOverlapPotential_add_nonempty_le_mass rows free
  have scale := Nat.mul_le_mul_left (r+2) initial
  rw [Nat.mul_add] at scale
  have scaleMass : 3*(r+2)*M = 2*(r+2)*M + (r+2)*M := by ring
  change 3*(r+2)*M ≤ 2*(2*r+3)*(∑ i, (kept i).length) +
    (r+2)*oppositePairOverlapPotential rows + oppositePairOverlapTail rows (r+1) at paid
  rw [scaleMass] at paid
  exact ⟨kept, sub, unique, by
    change 2*(r+2)*M + (r+2)*T ≤ 2*(2*r+3)*(∑ i, (kept i).length) + oppositePairOverlapTail rows (r+1)
    omega⟩

end DynamicPotential

end OnlineReachabilityPreservers
