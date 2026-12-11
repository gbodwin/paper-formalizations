import OnlineReachabilityPreservers.HalfSixShiftPhaseAverage

/-! Match row-specific phase choices to the available block budget. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- For offsets below the block width, identify the occupied blocks
by the last occupied block of each nonempty row. -/
theorem occupiedShiftedHalfSixBlockCount_eq_sum {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) (offset : Fin r → Fin L) :
    occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) =
      ∑ i, if rows i = [] then 0 else ((rows i).length-1+(offset i).val)/L+1 := by
  classical
  let phase (i : Fin r) := (offset i).val
  let J := ShiftedHalfSixBlockIndex rows L phase
  let pieces := shiftedHalfSixBlocks rows L phase
  let active : Finset J := univ.filter fun j => pieces j ≠ []
  let room (i : Fin r) := if rows i = [] then 0 else ((rows i).length-1+phase i)/L+1
  let slots := Σ i : Fin r, Fin (room i)
  have roomFit (j : active) : j.val.snd.val < room j.val.fst := by
    let i := j.val.fst
    obtain ⟨x,on⟩ := List.exists_mem_of_ne_nil (pieces j.val) (mem_filter.mp j.property).2
    obtain ⟨source, block⟩ : x ∈ rows i ∧ ((rows i).idxOf x+phase i)/L = j.val.snd.val := by
      simpa [pieces, shiftedHalfSixBlocks] using on
    have nonempty : rows i ≠ [] := fun empty => List.not_mem_nil (empty ▸ source)
    have within := List.idxOf_lt_length_of_mem source
    have rankBound : (rows i).idxOf x ≤ (rows i).length-1 := by omega
    change j.val.snd.val < room i
    dsimp only [room]
    rw [ite_eq_right nonempty, ← block]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right rankBound _))
  let record (j : active) : slots := ⟨j.val.fst,⟨j.val.snd.val,roomFit j⟩⟩
  have injective : Function.Injective record := by
    rintro ⟨⟨i,a⟩,on⟩ ⟨⟨j,b⟩,on'⟩ eq
    have row := congrArg (fun k : slots => k.fst) eq
    change i = j at row
    subst j
    have block := congrArg (fun k : slots => k.snd.val) eq
    change a.val = b.val at block
    obtain rfl := Fin.ext block
    rfl
  have surjective : Function.Surjective record := by
    rintro ⟨i,b⟩
    have nonempty : rows i ≠ [] := by
      intro empty
      have impossible := b.isLt
      simp [room,empty] at impossible
    have lenPos : 0 < (rows i).length := List.length_pos_iff.mpr nonempty
    have offFit : phase i < L := (offset i).isLt
    have last : b.val ≤ ((rows i).length-1+phase i)/L := by
      apply Nat.le_of_lt_succ
      simpa only [room, ite_eq_right nonempty] using b.isLt
    have upper : b.val*L ≤ (rows i).length-1+phase i :=
      (Nat.le_div_iff_mul_le positive).mp last
    let pos := b.val*L-phase i
    have posFit : pos < (rows i).length := by dsimp [pos]; omega
    have divBound : b.val < ((rows i).length+phase i)/L+1 := by
      exact Nat.lt_succ_of_le (last.trans
        (Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le _ _) _)))
    let j : J := ⟨i,⟨b.val,divBound⟩⟩
    have atBlock : (pos+phase i)/L = b.val := by
      by_cases left : b.val*L ≤ phase i
      · have zero : b.val=0 := by
          by_contra nz
          have grows := Nat.mul_le_mul_right L (show 1 ≤ b.val by omega)
          omega
        have posZero : pos=0 := Nat.sub_eq_zero_of_le left
        rw [posZero, Nat.zero_add, Nat.div_eq_of_lt offFit, zero]
      · dsimp only [pos]
        rw [Nat.sub_add_cancel (Nat.le_of_not_ge left), Nat.mul_div_cancel _ positive]
    let v := (rows i)[pos]'posFit
    have seen : v ∈ pieces j := by
      have vOn : v ∈ rows i := List.getElem_mem posFit
      have rank : (rows i).idxOf v = pos := (simple i).idxOf_getElem pos posFit
      simp only [pieces, shiftedHalfSixBlocks, List.mem_filter, decide_eq_true_eq]
      exact ⟨vOn,rank.symm ▸ atBlock⟩
    have activeJ : j ∈ active := mem_filter.mpr ⟨mem_univ _, fun empty => List.not_mem_nil (empty ▸ seen)⟩
    exact ⟨⟨j,activeJ⟩,rfl⟩
  have result := Fintype.card_congr (Equiv.ofBijective record ⟨injective,surjective⟩)
  simpa only [slots,Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin,active,pieces,phase,
    room,occupiedShiftedHalfSixBlockCount] using result


/-- The largest occupied count over offsets that keep short rows
unshifted. Empty rows contribute zero. -/
def shiftedHalfSixOccupiedBlockCeiling {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ) : ℕ :=
  ∑ i, if rows i = [] then 0 else if (rows i).length ≤ L then 1 else
    ((rows i).length-1+(L-1))/L+1

theorem occupiedShiftedHalfSixBlockCount_le_ceiling {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) (offset : Fin r → Fin L)
    (shortPhase : ∀ i, (rows i).length ≤ L → (offset i).val = 0) :
    occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤
      shiftedHalfSixOccupiedBlockCeiling rows L := by
  rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
  apply sum_le_sum
  intro i _
  by_cases empty : rows i = []
  · simp [empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    by_cases short : (rows i).length ≤ L
    · have rank : (rows i).length-1 < L := by omega
      simp [short, shortPhase i short, Nat.div_eq_of_lt rank]
    · rw [ite_eq_right short]
      apply Nat.succ_le_succ
      exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.le_sub_one_of_lt (offset i).isLt) _)

theorem shiftedHalfSixOccupiedBlockCeiling_attained {n r L : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (positive : 0 < L) :
    ∃ offset : Fin r → Fin L,
      (∀ i, (rows i).length ≤ L → (offset i).val = 0) ∧
      occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) =
        shiftedHalfSixOccupiedBlockCeiling rows L := by
  let offset (i : Fin r) : Fin L :=
    if (rows i).length ≤ L then ⟨0,positive⟩ else ⟨L-1,by omega⟩
  refine ⟨offset,fun i short => by simp [offset,short],?_⟩
  rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
  apply sum_congr rfl
  intro i _
  by_cases empty : rows i = []
  · simp [empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    by_cases short : (rows i).length ≤ L
    · have rank : (rows i).length-1 < L := by omega
      simp [offset, short, Nat.div_eq_of_lt rank]
    · simp [offset, short]

/-- The exact occupied profile supplies the uniform row test for the
indexed averaged-phase cleaner. -/
theorem regularization_list_output_average_half_six_of_averaged_shift_with_occupied_ceiling
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (countBound : shiftedHalfSixOccupiedBlockCeiling rows L ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixShiftSpanSum rows L + L*(16*(D*vertices.card + L*shiftedHalfSixOccupiedBlockCeiling rows L)) ≤ L*(63*M)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_averaged_shift_cover rows simple half positive countBound
    (fun offset shortPhase => occupiedShiftedHalfSixBlockCount_le_ceiling rows simple positive offset shortPhase)
    vertices support degree chargeBudget

/-- The exact occupied profile supplies the uniform row test for the
distinct nonempty averaged-phase cleaner. -/
theorem regularization_literal_output_average_half_six_of_averaged_shift_with_occupied_ceiling
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (countBound : shiftedHalfSixOccupiedBlockCeiling rows L ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixShiftSpanSum rows L + L*(16*(D*vertices.card + L*shiftedHalfSixOccupiedBlockCeiling rows L)) ≤ L*(63*M)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_literal_output_average_half_six_of_averaged_shift_cover rows simple half hn hp positive countBound
    (fun offset shortPhase => occupiedShiftedHalfSixBlockCount_le_ceiling rows simple positive offset shortPhase)
    vertexMass dense pCap vertices support degree chargeBudget


/-- Some allowed phase has charge at most the integer mean. -/
private theorem exists_member_le_mean {α : Type*} (allowed : Finset α)
    (nonempty : allowed.Nonempty) (charge : α → ℕ) :
    ∃ t ∈ allowed, charge t ≤ (∑ u ∈ allowed, charge u)/allowed.card := by
  by_contra! absent
  let total := ∑ u ∈ allowed, charge u
  let mean := total/allowed.card
  have bound : total < (mean+1)*allowed.card :=
    (Nat.div_lt_iff_lt_mul (card_pos.mpr nonempty)).mp (Nat.lt_succ_self _)
  have charges : ∑ _t ∈ allowed, (mean+1) ≤ total :=
    sum_le_sum fun t within => Nat.succ_le_of_lt (absent t within)
  simp only [sum_const, Nat.nsmul_eq_mul] at charges
  exact bound.not_ge (Nat.mul_comm _ _ ▸ charges)

/-- Add the rounded mean number of distinct marking endpoints over
each row's permitted phases. -/
noncomputable def halfSixRestrictedPhaseCharge {n r L : ℕ} (rows : Fin r → List (Fin n))
    (allowed : Fin r → Finset (Fin L)) : ℕ :=
  ∑ i, (∑ t ∈ allowed i, (halfSixShiftMarkedEndpoints rows i t).card)/(allowed i).card

/-- Choose phases within separate allowed sets and cover their
crossings at the sum of rounded mean endpoint counts. -/
theorem exists_halfSixShiftPhaseCover_of_restricted_phase_charge {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (allowed : Fin r → Finset (Fin L))
    (nonempty : ∀ i, (allowed i).Nonempty)
    (shortPhase : ∀ i t, t ∈ allowed i → (rows i).length ≤ L → t.val = 0) :
    ∃ offset : Fin r → Fin L, ∃ original : Finset (Fin r × Fin n),
      (∀ i, offset i ∈ allowed i) ∧
      ShiftedContiguousOppositeCover rows L (fun i => (offset i).val) original ∧
      (∀ i x y, ThreeBridgeCornerPairOn rows i x y →
        ((rows i).idxOf x+(offset i).val)/L ≠ ((rows i).idxOf y+(offset i).val)/L →
        (i,x) ∈ original ∨ (i,y) ∈ original) ∧
      original.card ≤ halfSixRestrictedPhaseCharge rows allowed := by
  choose offset permitted charge using fun i =>
    exists_member_le_mean (allowed i) (nonempty i)
      (fun t => (halfSixShiftMarkedEndpoints rows i t).card)
  obtain ⟨original,opposite,corners,card⟩ :=
    exists_halfSixShiftPhaseCover_of_endpoint_counts rows offset
      (fun i => shortPhase i (offset i) (permitted i))
  exact ⟨offset,original,permitted,opposite,corners,card.trans (sum_le_sum fun i _ => charge i)⟩

/-- Offsets respecting a prescribed row allowance. Short rows are kept
at phase zero. -/
def halfSixBudgetedPhases {n r L : ℕ} (rows : Fin r → List (Fin n))
    (blocks : Fin r → ℕ) (i : Fin r) : Finset (Fin L) :=
  univ.filter fun t => ((rows i).length ≤ L → t.val = 0) ∧
    (if rows i = [] then 0 else ((rows i).length-1+t.val)/L+1) ≤ blocks i

theorem halfSixBudgetedPhases_nonempty {n r L : ℕ} (rows : Fin r → List (Fin n))
    (blocks : Fin r → ℕ) (positive : 0 < L)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (i : Fin r) : (halfSixBudgetedPhases (L := L) rows blocks i).Nonempty := by
  refine ⟨⟨0,positive⟩,mem_filter.mpr ⟨mem_univ _,(fun _ => rfl),?_⟩⟩
  simpa only [Nat.add_zero] using minimum i

/-- The indexed cleaner applies row-specific allowances
before averaging the distinct endpoint costs. -/
theorem regularization_list_output_average_half_six_of_budgeted_phase_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixRestrictedPhaseCharge rows (halfSixBudgetedPhases (L := L) rows blocks) +
        16*(D*vertices.card + L*(∑ i, blocks i)) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let allowed := halfSixBudgetedPhases (L := L) rows blocks
  obtain ⟨offset,original,permitted,opp,corners,card⟩ :=
    exists_halfSixShiftPhaseCover_of_restricted_phase_charge rows allowed
      (halfSixBudgetedPhases_nonempty rows blocks positive minimum)
      (fun i t on => (mem_filter.mp on).2.1)
  have slots : occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ ∑ i, blocks i := by
    rw [occupiedShiftedHalfSixBlockCount_eq_sum rows simple positive]
    exact sum_le_sum fun i _ => (mem_filter.mp (permitted i)).2.2
  apply regularization_list_output_average_half_six_of_shifted_contiguous_covers
    rows simple half (fun i => (offset i).val) positive (slots.trans countBound)
    vertices support degree original opp corners
  exact (Nat.add_le_add (Nat.mul_le_mul_left 64 card)
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_left (Nat.mul_le_mul_left L slots) _))).trans chargeBudget

/-- The distinct nonempty cleaner applies row-specific allowances
before averaging the distinct endpoint costs. -/
theorem regularization_literal_output_average_half_six_of_budgeted_phase_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (blocks : Fin r → ℕ) (countBound : (∑ i, blocks i) ≤ p)
    (minimum : ∀ i, (if rows i = [] then 0 else ((rows i).length-1)/L+1) ≤ blocks i)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixRestrictedPhaseCharge rows (halfSixBudgetedPhases (L := L) rows blocks) +
        16*(D*vertices.card + L*(∑ i, blocks i)) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_budgeted_phase_charge rows simple half
        positive blocks countBound minimum vertices support degree chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers
