import OnlineReachabilityPreservers.HalfSixShiftedBoundaryBandPacking

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- One increasing row and its reversal on the same labels. -/
def longReverseRows (m : ℕ) : Fin 2 → List (Fin (8 * m)) :=
  ![List.finRange (8 * m), List.ofFn Fin.rev]

private theorem longReverseRows_idxOf_zero (m : ℕ) (v : Fin (8 * m)) :
    (longReverseRows m 0).idxOf v = v.val := by
  simp [longReverseRows, List.idxOf_finRange]

private theorem longReverseRows_idxOf_one (m : ℕ) (v : Fin (8 * m)) :
    (longReverseRows m 1).idxOf v = 8 * m - 1 - v.val := by
  rw [show longReverseRows m 1 = List.ofFn Fin.rev by rfl]
  have simple : (List.ofFn (Fin.rev : Fin (8 * m) → Fin (8 * m))).Nodup :=
    List.nodup_ofFn_ofInjective Fin.rev_injective
  let j : Fin (List.ofFn (Fin.rev : Fin (8 * m) → Fin (8 * m))).length :=
    ⟨v.rev.val, by rw [List.length_ofFn]; exact v.rev.isLt⟩
  have entry : (List.ofFn (Fin.rev : Fin (8 * m) → Fin (8 * m)))[j.val]'j.isLt = v := by
    rw [List.getElem_ofFn]
    exact Fin.rev_rev v
  have rank := simple.idxOf_getElem j j.isLt
  rw [entry] at rank
  rw [rank]
  change v.rev.val = 8 * m - 1 - v.val
  simp only [Fin.val_rev]
  omega

theorem longReverseRows_simple (m : ℕ) (i : Fin 2) :
    (longReverseRows m i).Nodup := by
  fin_cases i
  · exact List.nodup_finRange _
  · exact List.nodup_ofFn_ofInjective Fin.rev_injective

theorem longReverseRows_mass (m : ℕ) : (∑ i : Fin 2, (longReverseRows m i).length) = 16 * m := by
  simp [Fin.sum_univ_two, longReverseRows]
  omega

theorem longReverseRows_fullFree (m cutoff : ℕ) : BridgeFree (Before (longReverseRows m)) cutoff := by
  intro k _
  constructor
  intro b
  let injection : Fin (k + 2) → Fin 2 :=
    Fin.lastCases b.river b.arc
  have one : Function.Injective injection := by
    intro a c
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun c => ?_) c
      · intro _
        rfl
      · intro eq
        exact (b.river_ne_arc c (by simpa [injection] using eq)).elim
    · refine Fin.lastCases ?_ (fun c => ?_) c
      · intro eq
        exact (b.river_ne_arc a (by simpa [injection] using eq.symm)).elim
      · intro eq
        exact congrArg Fin.castSucc (b.distinctArcs (by simpa [injection] using eq))
  have size : k + 2 ≤ 2 := by simpa using Fintype.card_le_of_injective injection one
  have zero : k = 0 := by omega
  subst k
  let x := b.vertex 0
  let y := b.vertex (Fin.last 1)
  have river : Before (longReverseRows m) b.river x y := b.riverStep
  have arc : Before (longReverseRows m) (b.arc 0) x y := b.arcStep 0
  have incompatible (forward : Before (longReverseRows m) 0 x y)
      (reverse : Before (longReverseRows m) 1 x y) : False := by
    have f := forward.2.2
    have g := reverse.2.2
    rw [longReverseRows_idxOf_zero, longReverseRows_idxOf_zero] at f
    rw [longReverseRows_idxOf_one, longReverseRows_idxOf_one] at g
    omega
  have apart := b.river_ne_arc 0
  revert river arc apart
  generalize b.river = i
  generalize b.arc 0 = j
  fin_cases i <;> fin_cases j
  · simp
  · exact fun f g _ => incompatible f g
  · exact fun f g _ => incompatible g f
  · simp

/-- Offsets that put the cut in a different place in each row. -/
def longReverseOffsets {m : ℕ} (pos : 0 < m) : Fin 2 → Fin (4 * m) :=
  ![⟨0, by omega⟩, ⟨3 * m, by omega⟩]

private def longReverseX {m : ℕ} (t : Fin m) : Fin (8 * m) :=
  ⟨3 * m + t.val, by have := t.isLt; omega⟩

private def longReverseY {m : ℕ} (t : Fin m) : Fin (8 * m) :=
  ⟨5 * m + t.val, by have := t.isLt; omega⟩

private def longReverseQuartet {m : ℕ} (t : Fin m) : Finset (Fin 2 × Fin (8 * m)) :=
  {(0, longReverseX t), (0, longReverseY t), (1, longReverseY t), (1, longReverseX t)}

private theorem longReverseCutData {m : ℕ} (pos : 0 < m) (t : Fin m) :
    let rows := longReverseRows m
    let offset := longReverseOffsets pos
    let x := longReverseX t
    let y := longReverseY t
    let rank (i : Fin 2) (v : Fin (8 * m)) := (rows i).idxOf v + (offset i).val
    (rank 0 x) / (4 * m) = 0 ∧
    (rank 0 y) / (4 * m) = 1 ∧ m ≤ (rank 0 y) % (4 * m) ∧
    (rank 1 y) / (4 * m) = 1 ∧ m ≤ (rank 1 y) % (4 * m) ∧
    (rank 1 x) / (4 * m) = 1 ∧ m ≤ (rank 1 x) % (4 * m) := by
  dsimp only
  rw [longReverseRows_idxOf_zero, longReverseRows_idxOf_zero,
    longReverseRows_idxOf_one, longReverseRows_idxOf_one]
  change (3 * m + t.val + 0) / (4 * m) = 0 ∧
    (5 * m + t.val + 0) / (4 * m) = 1 ∧ m ≤ (5 * m + t.val + 0) % (4 * m) ∧
    (8 * m - 1 - (5 * m + t.val) + 3 * m) / (4 * m) = 1 ∧
      m ≤ (8 * m - 1 - (5 * m + t.val) + 3 * m) % (4 * m) ∧
    (8 * m - 1 - (3 * m + t.val) + 3 * m) / (4 * m) = 1 ∧
      m ≤ (8 * m - 1 - (3 * m + t.val) + 3 * m) % (4 * m)
  have ht := t.isLt
  have first : (3 * m + t.val) / (4 * m) = 0 := Nat.div_eq_of_lt (by omega)
  have place {a : ℕ} (lo : 4 * m ≤ a) (hi : a < 8 * m) : a / (4 * m) = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have second := place (a := 5 * m + t.val) (by omega) (by omega)
  have third := place (a := 8 * m - 1 - (5 * m + t.val) + 3 * m) (by omega) (by omega)
  have fourth := place (a := 8 * m - 1 - (3 * m + t.val) + 3 * m) (by omega) (by omega)
  simp only [Nat.add_zero, first, second, third, fourth, true_and]
  have a := Nat.mod_add_div (5 * m + t.val) (4 * m)
  have b := Nat.mod_add_div (8 * m - 1 - (5 * m + t.val) + 3 * m) (4 * m)
  have c := Nat.mod_add_div (8 * m - 1 - (3 * m + t.val) + 3 * m) (4 * m)
  rw [second, Nat.mul_one] at a
  rw [third, Nat.mul_one] at b
  rw [fourth, Nat.mul_one] at c
  omega

private theorem longReverseQuartet_residual {m : ℕ} (pos : 0 < m) (t : Fin m) :
    longReverseQuartet t ∈ halfSixResidualShiftedConstraints (longReverseRows m) (longReverseOffsets pos)
      (halfSixShiftedBoundarySeed (longReverseRows m) (longReverseOffsets pos) m) := by
  let rows := longReverseRows m
  let offset := longReverseOffsets pos
  let x := longReverseX t
  let y := longReverseY t
  let block (i : Fin 2) (v : Fin (8 * m)) := ((rows i).idxOf v + (offset i).val) / (4 * m)
  let residue (i : Fin 2) (v : Fin (8 * m)) := ((rows i).idxOf v + (offset i).val) % (4 * m)
  obtain ⟨q0x, q0y, r0y, q1y, r1y, q1x, r1x⟩ : block 0 x = 0 ∧ block 0 y = 1 ∧
      m ≤ residue 0 y ∧ block 1 y = 1 ∧ m ≤ residue 1 y ∧ block 1 x = 1 ∧ m ≤ residue 1 x :=
    longReverseCutData pos t
  have ht := t.isLt
  have live (i : Fin 2) (v : Fin (8 * m)) : v ∈ rows i := by
    fin_cases i
    · exact List.mem_finRange v
    · exact List.mem_ofFn.mpr ⟨v.rev, Fin.rev_rev _⟩
  have forward : Before rows 0 x y := by
    refine ⟨live 0 x, live 0 y, ?_⟩
    change (longReverseRows m 0).idxOf x < (longReverseRows m 0).idxOf y
    rw [longReverseRows_idxOf_zero, longReverseRows_idxOf_zero]
    change 3 * m + t.val < 5 * m + t.val
    omega
  have reverse : Before rows 1 y x := by
    refine ⟨live 1 y, live 1 x, ?_⟩
    change (longReverseRows m 1).idxOf y < (longReverseRows m 1).idxOf x
    rw [longReverseRows_idxOf_one, longReverseRows_idxOf_one]
    change 8 * m - 1 - (5 * m + t.val) < 8 * m - 1 - (3 * m + t.val)
    omega
  refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨(0, 1, x, y),
    mem_filter.mpr ⟨mem_univ _, (show (0 : Fin 2) ≠ 1 by decide), forward, reverse, ?_, ?_⟩, rfl⟩), ?_⟩
  · change block 0 x ≠ block 0 y
    rw [q0x, q0y]
    decide
  · change block 1 y = block 1 x
    rw [q1y, q1x]
  · apply Finset.disjoint_left.mpr
    intro cell on marked
    have seed : 0 < block cell.1 cell.2 ∧ residue cell.1 cell.2 < m := (mem_filter.mp marked).2
    simp only [longReverseQuartet, mem_insert, mem_singleton] at on
    rcases on with rfl | rfl | rfl | rfl
    · change 0 < block 0 x ∧ _ at seed
      omega
    · exact (not_lt_of_ge r0y) seed.2
    · exact (not_lt_of_ge r1y) seed.2
    · exact (not_lt_of_ge r1x) seed.2

private theorem longReverseQuartet_mem_rank {m : ℕ} {t : Fin m} {cell : Fin 2 × Fin (8 * m)}
    (on : cell ∈ longReverseQuartet t) : cell.2.val = 3 * m + t.val ∨ cell.2.val = 5 * m + t.val := by
  simp only [longReverseQuartet, mem_insert, mem_singleton] at on
  rcases on with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem longReverseQuartet_injective {m : ℕ} : Function.Injective (@longReverseQuartet m) := by
  intro a b same
  have own : (0, longReverseX a) ∈ longReverseQuartet a := by simp [longReverseQuartet]
  have other := longReverseQuartet_mem_rank (same ▸ own)
  change 3 * m + a.val = 3 * m + b.val ∨ 3 * m + a.val = 5 * m + b.val at other
  apply Fin.ext
  have aLt := a.isLt
  rcases other with h | h <;> omega

/-- The two rows have a packing of residual quartets of size one sixteenth of their mass. -/
theorem exists_longReverseResidualPacking {m : ℕ} (pos : 0 < m) :
    ∃ packing ⊆ halfSixResidualShiftedConstraints (longReverseRows m) (longReverseOffsets pos)
      (halfSixShiftedBoundarySeed (longReverseRows m) (longReverseOffsets pos) m),
      (packing : Set (Finset (Fin 2 × Fin (8 * m)))).PairwiseDisjoint id ∧ packing.card = m := by
  refine ⟨univ.image longReverseQuartet, ?_, ?_, ?_⟩
  · intro edge on
    obtain ⟨t, _, rfl⟩ := mem_image.mp on
    exact longReverseQuartet_residual pos t
  · intro a aOn b bOn apart
    obtain ⟨u, _, rfl⟩ := mem_image.mp aOn
    obtain ⟨v, _, rfl⟩ := mem_image.mp bOn
    apply Finset.disjoint_left.mpr
    intro cell atU atV
    have uLt := u.isLt
    have vLt := v.isLt
    have same : u.val = v.val := by
      rcases longReverseQuartet_mem_rank atU with uRank | uRank <;>
        rcases longReverseQuartet_mem_rank atV with vRank | vRank <;> omega
    exact apart (congrArg longReverseQuartet (Fin.ext same))
  · rw [card_image_of_injective _ longReverseQuartet_injective]
    simp

/-- With aligned cuts, the ascending and descending rows put
exactly the same two groups of labels in their blocks. -/
theorem longReverseRows_zeroPhase_no_active_constraints {m : ℕ} (pos : 0 < m) :
    halfSixActiveShiftedConstraints (longReverseRows m)
      (fun _ => (⟨0, by omega⟩ : Fin (4 * m))) = ∅ := by
  let block (i : Fin 2) (v : Fin (8 * m)) := (longReverseRows m i).idxOf v / (4 * m)
  have below (v : Fin (8 * m)) (lo : v.val < 4 * m) : block 0 v = 0 ∧ block 1 v = 1 := by
    have h := v.isLt
    change (longReverseRows m 0).idxOf v / (4 * m) = 0 ∧
      (longReverseRows m 1).idxOf v / (4 * m) = 1
    rw [longReverseRows_idxOf_zero, longReverseRows_idxOf_one]
    exact ⟨Nat.div_eq_of_lt lo, Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  have above (v : Fin (8 * m)) (hi : 4 * m ≤ v.val) : block 0 v = 1 ∧ block 1 v = 0 := by
    have h := v.isLt
    change (longReverseRows m 0).idxOf v / (4 * m) = 1 ∧
      (longReverseRows m 1).idxOf v / (4 * m) = 0
    rw [longReverseRows_idxOf_zero, longReverseRows_idxOf_one]
    exact ⟨Nat.div_eq_of_lt_le (by omega) (by omega), Nat.div_eq_of_lt (by omega)⟩
  have aligned (x y : Fin (8 * m)) : block 0 x = block 0 y ↔ block 1 x = block 1 y := by
    rcases lt_or_ge x.val (4 * m) with xl | xh <;> rcases lt_or_ge y.val (4 * m) with yl | yh
    · rw [(below x xl).1, (below y yl).1, (below x xl).2, (below y yl).2]
      simp
    · rw [(below x xl).1, (above y yh).1, (below x xl).2, (above y yh).2]
      simp
    · rw [(above x xh).1, (below y yl).1, (above x xh).2, (below y yl).2]
      simp
    · rw [(above x xh).1, (above y yh).1, (above x xh).2, (above y yh).2]
      simp
  apply eq_empty_iff_forall_notMem.mpr
  intro edge active
  rcases mem_union.mp active with corner | opposite
  · obtain ⟨⟨i, x, y⟩, on, rfl⟩ := mem_image.mp corner
    obtain ⟨⟨bridge, _⟩, _⟩ := (mem_filter.mp on).2
    exact (longReverseRows_fullFree m 3 (by decide)).false bridge
  · obtain ⟨⟨i, j, x, y⟩, on, rfl⟩ := mem_image.mp opposite
    obtain ⟨apart, _, _, cross, live⟩ := (mem_filter.mp on).2
    change ((longReverseRows m i).idxOf x + 0) / (4 * m) ≠
      ((longReverseRows m i).idxOf y + 0) / (4 * m) at cross
    change ((longReverseRows m j).idxOf y + 0) / (4 * m) =
      ((longReverseRows m j).idxOf x + 0) / (4 * m) at live
    simp only [Nat.add_zero] at cross live
    change block i x ≠ block i y at cross
    change block j y = block j x at live
    fin_cases i <;> fin_cases j
    · exact apart rfl
    · exact cross ((aligned x y).mpr live.symm)
    · exact cross ((aligned x y).mp live.symm)
    · exact apart rfl

/-- Growing the band cannot alone give a uniform inverse-band
bound on the residual packing over all offset profiles. -/
theorem no_uniform_inverse_band_bound_longReverseResidualPacking :
    ¬ ∃ C : ℕ, ∀ (m : ℕ) (pos : 0 < m) (packing : Finset (Finset (Fin 2 × Fin (8 * m)))),
      packing ⊆ halfSixResidualShiftedConstraints (longReverseRows m) (longReverseOffsets pos)
        (halfSixShiftedBoundarySeed (longReverseRows m) (longReverseOffsets pos) m) →
      (packing : Set (Finset (Fin 2 × Fin (8 * m)))).PairwiseDisjoint id →
      m * packing.card ≤ C * (∑ i : Fin 2, (longReverseRows m i).length) := by
  rintro ⟨C, bound⟩
  let m := 16 * C + 1
  have pos : 0 < m := by dsimp [m]; omega
  obtain ⟨packing, within, apart, count⟩ := exists_longReverseResidualPacking pos
  have budget := bound m pos packing within apart
  rw [count, longReverseRows_mass] at budget
  have product : m * m ≤ (16 * C) * m := by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using budget
  have smaller := Nat.le_of_mul_le_mul_right product pos
  dsimp [m] at smaller
  omega

end OnlineReachabilityPreservers
