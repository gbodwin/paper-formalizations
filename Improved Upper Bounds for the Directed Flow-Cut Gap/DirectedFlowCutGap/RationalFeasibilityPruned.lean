import DirectedFlowCutGap.RationalFourierMotzkin
import Mathlib.Data.List.Dedup

/-! A decision-only exact elimination drops duplicate rows and tautologies
between projections, retaining rejected constant rows. -/
namespace DirectedFlowCutGap.RationalFeasibilityPruned

open RationalFourierMotzkin (Row Satisfies solve reduce)

private def key {n : ℕ} (r : Row n) : Vector ℚ n × ℚ :=
  (Vector.ofFn r.coeff,r.constant)

private def decode {n : ℕ} (item : Vector ℚ n × ℚ) : Row n :=
  ⟨item.1.get,item.2⟩

private theorem decode_key {n : ℕ} (r : Row n) : decode (key r) = r := by
  cases r with
  | mk coeff constant =>
    have agrees : (Vector.ofFn coeff).get = coeff := by
      funext i
      exact Vector.getElem_ofFn i.isLt
    simp [decode,key,agrees]

private def distinct {n : ℕ} (rows : List (Row n)) : List (Row n) :=
  (rows.map key).dedup.map decode

private theorem mem_distinct {n : ℕ} (rows : List (Row n)) (r : Row n) :
    r ∈ distinct rows ↔ r ∈ rows := by
  simp only [distinct,List.mem_map,List.mem_dedup]
  constructor
  · rintro ⟨item,⟨prior,member,rfl⟩,equal⟩
    rw [decode_key] at equal
    exact equal ▸ member
  · intro member
    exact ⟨key r,⟨r,member,rfl⟩,decode_key r⟩

private def constantOnly {n : ℕ} (r : Row n) : Bool :=
  (List.finRange n).all fun i => r.coeff i == 0

private theorem constant_eval {n : ℕ} (r : Row n) (only : constantOnly r = true)
    (x : Fin n → ℚ) : r.eval x = r.constant := by
  unfold Row.eval
  have zero (i : Fin n) : r.coeff i = 0 := beq_iff_eq.mp (List.all_eq_true.mp only i (List.mem_finRange i))
  simp [zero]

private def useful {n : ℕ} (r : Row n) : Bool := !(constantOnly r && decide (0 ≤ r.constant))

private def divisor {n : ℕ} (r : Row n) : ℚ :=
  match (List.finRange n).find? (fun i => decide (0 < |r.coeff i|)) with
  | none => 1
  | some i => if 0 < |r.coeff i| then |r.coeff i| else 1

private theorem divisor_pos {n : ℕ} (r : Row n) : 0 < divisor r := by
  unfold divisor
  split
  · exact one_pos
  · split
    · assumption
    · exact one_pos

private def standard {n : ℕ} (r : Row n) : Row n :=
  let scale := (divisor r)⁻¹
  ⟨fun i => scale*r.coeff i,scale*r.constant⟩

private theorem standard_value {n : ℕ} (r : Row n) (x : Fin n → ℚ) :
    (standard r).eval x = (divisor r)⁻¹*r.eval x := by
  simp only [standard,Row.eval,Rat.cast_id,mul_add,Finset.mul_sum,mul_assoc]

private theorem standard_iff {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) :
    Satisfies (rows.map standard) x ↔ Satisfies rows x := by
  constructor
  · intro checks r member
    have h := checks _ (List.mem_map.mpr ⟨r,member,rfl⟩)
    rw [standard_value,mul_nonneg_iff_of_pos_left (inv_pos.mpr (divisor_pos r))] at h
    exact h
  · intro checks r member
    obtain ⟨base,inside,rfl⟩ := List.mem_map.mp member
    rw [standard_value,mul_nonneg_iff_of_pos_left (inv_pos.mpr (divisor_pos base))]
    exact checks base inside

private theorem keep_iff {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) :
    Satisfies (rows.filter useful) x ↔ Satisfies rows x := by
  constructor
  · intro checks r member
    by_cases keep : useful r = true
    · exact checks r (List.mem_filter.mpr ⟨member,keep⟩)
    · have dropped : constantOnly r = true ∧ 0 ≤ r.constant := by
        simpa [useful] using keep
      rw [constant_eval r dropped.1 x]
      exact dropped.2
  · intro checks r member
    exact checks r (List.mem_filter.mp member).1

private def clean {n : ℕ} (rows : List (Row n)) : List (Row n) :=
  distinct ((rows.filter useful).map standard)

private theorem clean_iff {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) :
    Satisfies (clean rows) x ↔ Satisfies rows x := by
  simp only [clean,Satisfies,mem_distinct]
  change Satisfies ((rows.filter useful).map standard) x ↔ Satisfies rows x
  rw [standard_iff,keep_iff]

private theorem solve_some_iff {n : ℕ} (rows : List (Row n)) :
    (solve n rows).isSome = true ↔ ∃ x : Fin n → ℚ, Satisfies rows x := by
  constructor
  · intro yes
    obtain ⟨x,proof⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨x,RationalFourierMotzkin.solve_sound _ _ proof⟩
  · rintro ⟨x,proof⟩
    exact RationalFourierMotzkin.solve_complete _ x proof

private theorem clean_solve {n : ℕ} (rows : List (Row n)) :
    (solve n (clean rows)).isSome = (solve n rows).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [solve_some_iff,clean_iff]

private def contradictory {n : ℕ} (rows : List (Row n)) : Bool :=
  rows.any fun r => constantOnly r && decide (r.constant < 0)

private theorem contradictory_reject {n : ℕ} (rows : List (Row n))
    (bad : contradictory rows = true) : (solve n rows).isSome = false := by
  apply Bool.eq_false_iff.mpr
  rintro yes
  obtain ⟨x,checks⟩ := (solve_some_iff rows).mp yes
  obtain ⟨r,inRows,only,neg⟩ : ∃ r ∈ rows, constantOnly r = true ∧ r.constant < 0 := by
    simpa [contradictory,List.any_eq_true] using bad
  have paid := checks _ inRows
  rw [constant_eval r only x] at paid
  exact not_lt_of_ge paid neg

def feasible : (n : ℕ) → List (Row n) → Bool
  | 0,rows => rows.all fun r => decide (0 ≤ r.constant)
  | n+1,rows =>
    if contradictory rows then false else feasible n (reduce (clean rows))

theorem feasible_eq (n : ℕ) (rows : List (Row n)) :
    feasible n rows = (solve n rows).isSome := by
  induction n with
  | zero =>
    rw [feasible,RationalFourierMotzkin.solve_zero]
    split <;> simp_all
  | succ n ih =>
    unfold feasible
    split
    · exact (contradictory_reject _ ‹_›).symm
    · rw [ih,← clean_solve rows,RationalFourierMotzkin.solve_step,Option.isSome_map]

end DirectedFlowCutGap.RationalFeasibilityPruned
