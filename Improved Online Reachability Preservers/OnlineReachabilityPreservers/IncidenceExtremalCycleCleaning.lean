import OnlineReachabilityPreservers.IncidenceBalancedMaximumRouteCycles
import OnlineReachabilityPreservers.IncidenceDegreeBalanceObstructions
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Original-average cleaning using short cycles at overloaded endpoints. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset SimpleGraph

/-- Keep every incidence outside short cycles, and also keep a cyclic
incidence when both of its endpoints meet the given side's cap. -/
noncomputable def retainIncidencesAtCappedEndpoints {n p : ℕ}
    (rows : Fin p → List (Fin n)) (k rowCap degreeCap : ℕ) (i : Fin p) : List (Fin n) := by
  classical
  exact (rows i).filter fun v => decide (i ∈ occurrencesOutsideShortCycles rows v (4*k) ∨
    ((rows i).length ≤ rowCap ∧ (occurrences (fun j => (rows j).toFinset) v).card ≤ degreeCap))

private theorem exists_le_floor_average {q : ℕ} (positive : 0 < q) (values : Fin q → ℕ) :
    ∃ i, values i ≤ (∑ j, values j)/q := by
  by_contra! exceed
  have total := sum_le_sum (s := (univ : Finset (Fin q))) (fun i _ => Nat.succ_le_of_lt (exceed i))
  have below := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self ((∑ j, values j)/q))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm q] at total
  omega

private theorem exists_vertex_le_floor_mean {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (hn : 0 < n) :
    ∃ y, (occurrences (fun j => (rows j).toFinset) y).card ≤ (∑ i, (rows i).length)/n := by
  have mass : (∑ v, (occurrences (fun i => (rows i).toFinset) v).card) = (∑ i, (rows i).length) := by
    rw [sum_occurrences]
    exact sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))
  simpa only [mass] using exists_le_floor_average hn (fun v => (occurrences (fun i => (rows i).toFinset) v).card)

private theorem floor_mean_plus_one_le_four_means {m q : ℕ} (positive : 0 < q) (dense : q ≤ m) :
    m/q+1 ≤ 4*m/q := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Nat.add_mul, one_mul]
  have width := Nat.div_mul_le_self m q
  omega

private theorem retainIncidencesAtCappedEndpoints_upper_caps {n p k : ℕ}
    {rows : Fin p → List (Fin n)} (simple : ∀ i, (rows i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (rowCycle : ∀ {i j}, (rows i).length+1 < (rows j).length → ∀ v ∈ rows j,
      ∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
        c.IsCycle ∧ s(Sum.inl j,Sum.inr v) ∈ c.edges ∧ c.length ≤ 4*k)
    (degreeBound : ∀ x y, (occurrencesOutsideShortCycles rows x (4*k)).card ≤
      (occurrences (fun r => (rows r).toFinset) y).card+1)
    (rowCap degreeCap : ℕ)
    (rowRoom : (∑ i, (rows i).length)/p+1 ≤ rowCap)
    (degreeRoom : (∑ i, (rows i).length)/n+1 ≤ degreeCap) :
    let kept := retainIncidencesAtCappedEndpoints rows k rowCap degreeCap
    (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i, (kept i).length ≤ rowCap) ∧
      ∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ degreeCap := by
  classical
  let kept := retainIncidencesAtCappedEndpoints rows k rowCap degreeCap
  change (∀ i, (kept i).Sublist (rows i)) ∧
    (∀ i, (kept i).length ≤ rowCap) ∧
    ∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ degreeCap
  have sub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have memKept (i v) : v ∈ kept i ↔ v ∈ rows i ∧
      (i ∈ occurrencesOutsideShortCycles rows v (4*k) ∨
        ((rows i).length ≤ rowCap ∧ (occurrences (fun j => (rows j).toFinset) v).card ≤ degreeCap)) := by
    simp only [kept, retainIncidencesAtCappedEndpoints, List.mem_filter, decide_eq_true_eq]
  refine ⟨sub,?_,?_⟩
  · obtain ⟨i, iSmall⟩ := exists_le_floor_average hp (fun j => (rows j).length)
    intro j
    by_cases fits : (rows j).length ≤ rowCap
    · exact (sub j).length_le.trans fits
    have gap : (rows i).length+1 < (rows j).length := lt_of_le_of_lt ((Nat.add_le_add_right iSmall 1).trans rowRoom)
      (Nat.lt_of_not_ge fits)
    have empty : kept j = [] := List.eq_nil_iff_forall_not_mem.mpr (fun v on => by
      obtain ⟨original, safe | bounded⟩ := (memKept j v).mp on
      · have noCycle : ¬ ∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
            c.IsCycle ∧ s(Sum.inl j,Sum.inr v) ∈ c.edges ∧ c.length ≤ 4*k :=
          (Finset.mem_filter.mp safe).2
        exact noCycle (rowCycle gap v original)
      · exact fits bounded.1)
    simp [empty]
  · obtain ⟨y, ySmall⟩ := exists_vertex_le_floor_mean rows simple hn
    intro v
    let original := occurrences (fun j => (rows j).toFinset) v
    let remaining := occurrences (fun j => (kept j).toFinset) v
    change remaining.card ≤ degreeCap
    have present (i) (on : i ∈ remaining) : v ∈ kept i := by
      simpa only [remaining, mem_occurrences, List.mem_toFinset] using on
    by_cases fits : original.card ≤ degreeCap
    · apply (card_le_card (s := remaining) (t := original) ?_).trans fits
      intro i on
      simpa only [original, mem_occurrences, List.mem_toFinset] using (sub i).subset (present i on)
    have subset : remaining ⊆ occurrencesOutsideShortCycles rows v (4*k) := by
      intro i on
      obtain ⟨_, safe | bounded⟩ := (memKept i v).mp (present i on)
      · exact safe
      · exact (fits bounded.2).elim
    exact (card_le_card subset).trans ((degreeBound v y).trans ((Nat.add_le_add_right ySmall 1).trans degreeRoom))

/-- A maximum of either bridge mode can be selected so that deleting only
short-cycle incidences touching an endpoint above four times its starting
average yields a sublist family with both upper caps. -/
theorem exists_indexed_maximum_with_capped_cycle_remainder {n p k : ℕ} (half : Bool)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < k) :
    ∃ rows : Fin p → List (Fin n), (∀ j, (rows j).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
        (∑ j, (other j).length) ≤ ∑ j, (rows j).length) ∧
      let M := ∑ i, (rows i).length
      let kept := retainIncidencesAtCappedEndpoints rows k (4*M/p) (4*M/n)
      (∀ i, (kept i).Sublist (rows i)) ∧
        (∀ i, (kept i).length ≤ 4*M/p) ∧
        ∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ 4*M/n := by
  obtain ⟨base, baseSimple, baseFree, baseMaximal, baseMinimal⟩ :=
    localOrderExtremal_minimum_rowLengthEnergy n p k half hn hp
  obtain ⟨rows, simple, free, lengths, degreeMinimal⟩ :=
    localOrderAdmissible_min_vertexDegreeEnergy_of_profile base baseSimple baseFree
  have mass : (∑ j, (rows j).length) = ∑ j, (base j).length :=
    sum_congr rfl (fun j _ => lengths j)
  have energy : rowLengthEnergy rows = rowLengthEnergy base :=
    sum_congr rfl (fun j _ => congrArg (· ^ 2) (lengths j))
  obtain ⟨denseRows, denseSimple, denseAllowed, _, dense, long⟩ := localOrderExtremal_isDense n p k half hn hp
  have maxMass := (baseMaximal denseRows denseSimple denseAllowed).trans_eq mass.symm
  refine ⟨rows, simple, free, (fun other valid legal => (baseMaximal other valid legal).trans_eq mass.symm), ?_⟩
  refine retainIncidencesAtCappedEndpoints_upper_caps simple hn hp (fun {i j} gap v on => ?_)
    (minimum_vertexDegreeEnergy_occurrences_outside_short_cycles_le simple free degreeMinimal) _ _
    (floor_mean_plus_one_le_four_means hp (long.trans maxMass))
    (floor_mean_plus_one_le_four_means hn (dense.trans maxMass))
  exact minimum_rowLengthEnergy_long_row_incidence_on_cycle simple free
    (fun other valid legal sameMass => energy.trans_le (baseMinimal other valid legal (sameMass.trans mass)))
    positive i j gap v on

/-- The same cap property holds at an exact distinct nonempty maximum,
for cutoff at least two. The trimmed sublists can include empty rows. -/
theorem exists_literal_maximum_with_capped_cycle_remainder {n p k : ℕ} (half : Bool)
    (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (feasible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ j, rows j ≠ [] ∧ (rows j).Nodup) ∧ localOrderAdmissible half k rows) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ j, rows j ≠ [] ∧ (rows j).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ j, other j ≠ [] ∧ (other j).Nodup) → localOrderAdmissible half k other →
        (∑ j, (other j).length) ≤ ∑ j, (rows j).length) ∧
      let M := ∑ i, (rows i).length
      let kept := retainIncidencesAtCappedEndpoints rows k (4*M/p) (4*M/n)
      (∀ i, (kept i).Sublist (rows i)) ∧
        (∀ i, (kept i).length ≤ 4*M/p) ∧
        ∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ 4*M/n := by
  obtain ⟨base, baseDistinct, baseValid, baseFree, baseMaximal, baseMinimal⟩ :=
    localOrderDistinctExtremal_minimum_rowLengthEnergy half hp feasible
  obtain ⟨rows, distinct, valid, free, lengths, degreeMinimal⟩ :=
    localOrderDistinct_min_vertexDegreeEnergy_of_profile base baseDistinct baseValid baseFree
  have simple (j) : (rows j).Nodup := (valid j).2
  have nonempty (j) : rows j ≠ [] := (valid j).1
  have mass : (∑ j, (rows j).length) = ∑ j, (base j).length :=
    sum_congr rfl (fun j _ => lengths j)
  have energy : rowLengthEnergy rows = rowLengthEnergy base :=
    sum_congr rfl (fun j _ => congrArg (· ^ 2) (lengths j))
  obtain ⟨denseRows, denseDistinct, denseValid, denseAllowed, _, dense, long⟩ :=
    localOrderDistinctExtremal_isDense half hp feasible
  have maxMass := (baseMaximal denseRows denseDistinct denseValid denseAllowed).trans_eq mass.symm
  refine ⟨rows, distinct, valid, free,
    (fun other di va le => (baseMaximal other di va le).trans_eq mass.symm), ?_⟩
  refine retainIncidencesAtCappedEndpoints_upper_caps simple hn hp (fun {i j} gap v on => ?_)
    (literal_minimum_vertexDegreeEnergy_occurrences_outside_short_cycles_le
      simple free distinct nonempty two degreeMinimal) _ _
    (floor_mean_plus_one_le_four_means hp (long.trans maxMass))
    (floor_mean_plus_one_le_four_means hn (dense.trans maxMass))
  exact literal_minimum_rowLengthEnergy_long_row_incidence_on_cycle simple free distinct nonempty two
    (fun other di va le sameMass => energy.trans_le (baseMinimal other di va le (sameMass.trans mass)))
    i j gap v on

/-- If the tagged cycle-edge deletion discards at most one quarter of
the incidences, peeling produces a witness with the four frozen caps
and at least one quarter of the original mass. -/
theorem regularization_list_frozen_of_capped_cycle_remainder {n p k : ℕ} {half : Bool}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : localOrderAdmissible half k rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    let kept := retainIncidencesAtCappedEndpoints rows k (4*M/p) (4*M/n)
    (∀ i, (kept i).length ≤ 4*M/p) →
    (∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ 4*M/n) →
    4 * (∑ i, ((rows i).length - (kept i).length)) ≤ M →
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 4 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  let kept := retainIncidencesAtCappedEndpoints rows k (4*M/p) (4*M/n)
  dsimp only
  intro lengthCap degreeCap discarded
  have sub (i) : (kept i).Sublist (rows i) := List.filter_sublist
  have partition : (∑ i, ((rows i).length - (kept i).length)) + (∑ i, (kept i).length) = M := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (sub i).length_le)
  have enough : 3 * M ≤ 4 * (∑ i, (kept i).length) := by
    change 4 * (∑ i, ((rows i).length - (kept i).length)) ≤ M at discarded
    omega
  apply regularization_list_frozen_after_caps_with_ratios_of_mass
    (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1)
    kept (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist simple sub free)
    hn hp dense long (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
    lengthCap degreeCap (sum_le_sum fun i _ => (sub i).length_le)
  simp
  omega

/-- When the original mean length exceeds four, the same capped remainder
and mass condition yield distinct nonempty paths. -/
theorem regularization_literal_frozen_of_capped_cycle_remainder {n p k : ℕ} {half : Bool}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : localOrderAdmissible half k rows) (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (dense : n ≤ ∑ i, (rows i).length) (long : 4*p < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    let kept := retainIncidencesAtCappedEndpoints rows k (4*M/p) (4*M/n)
    (∀ i, (kept i).length ≤ 4*M/p) →
    (∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ 4*M/n) →
    4 * (∑ i, ((rows i).length - (kept i).length)) ≤ M →
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 4 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  dsimp only
  intro lengthCap degreeCap discarded
  obtain ⟨v,vFit,q,qFit,clean,valid,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_of_capped_cycle_remainder rows simple free hn hp dense (by omega)
      lengthCap degreeCap discarded
  have halfFree : HalfBridgeFree (SourceAudit.BeforeIn clean) k := by
    cases half
    · exact BridgeFree.halfFree allowed
    · exact allowed
  obtain ⟨distinct,nonempty⟩ := frozen_length_distinct_of_large_mean valid halfFree two hp long caps
  exact ⟨v,vFit,q,qFit,clean,distinct,fun i => ⟨nonempty i,valid i⟩,allowed,lower,upper,caps⟩

/-- The incidences at rows above the cap, regardless of which incidences
are on short cycles. -/
def incidencesAtOverlongRows {n p : ℕ} (rows : Fin p → List (Fin n)) (cap : ℕ) : ℕ :=
  ∑ i, if cap < (rows i).length then (rows i).length else 0

/-- Count incidences on short cycles at labels originally above the
degree cap. -/
noncomputable def cyclicIncidencesAtHighDegreeLabels {n p : ℕ}
    (rows : Fin p → List (Fin n)) (k cap : ℕ) : ℕ := by
  classical
  exact ∑ i, ((rows i).filter fun v => decide (i ∉ occurrencesOutsideShortCycles rows v (4*k) ∧
    cap < (occurrences (fun j => (rows j).toFinset) v).card)).length

/-- The mass lost in cap-targeted cycle deletion is bounded by the mass
at overlong rows and the cyclic incidences at high-degree labels. -/
theorem capped_cycle_remainder_loss_le_overload_mass {n p : ℕ} (rows : Fin p → List (Fin n))
    (k rowCap degreeCap : ℕ) :
    (∑ i, ((rows i).length -
      (retainIncidencesAtCappedEndpoints rows k rowCap degreeCap i).length)) ≤
    incidencesAtOverlongRows rows rowCap + cyclicIncidencesAtHighDegreeLabels rows k degreeCap := by
  classical
  unfold incidencesAtOverlongRows cyclicIncidencesAtHighDegreeLabels
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases fits : (rows i).length ≤ rowCap
  · let preserve (v : Fin n) := decide (i ∈ occurrencesOutsideShortCycles rows v (4*k) ∨
      ((rows i).length ≤ rowCap ∧ (occurrences (fun j => (rows j).toFinset) v).card ≤ degreeCap))
    have same (v : Fin n) : (!preserve v) =
        decide (i ∉ occurrencesOutsideShortCycles rows v (4*k) ∧
          degreeCap < (occurrences (fun j => (rows j).toFinset) v).card) := by
      apply Bool.eq_iff_iff.mpr
      simp [preserve,fits,not_le]
    have split := List.length_eq_length_filter_add (l := rows i) preserve
    rw [funext same] at split
    change (rows i).length - ((rows i).filter preserve).length ≤ _
    rw [ite_eq_right (not_lt_of_ge fits),zero_add]
    omega
  · rw [ite_eq_left (Nat.lt_of_not_ge fits)]
    omega

/-- If both kinds of overload account for at most one eighth of the
original mass, the capped cycle remainder proves frozen regularity. -/
theorem regularization_list_frozen_of_small_cycle_overload_mass {n p k : ℕ} {half : Bool}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : localOrderAdmissible half k rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    let kept := retainIncidencesAtCappedEndpoints rows k (4*M/p) (4*M/n)
    (∀ i, (kept i).length ≤ 4*M/p) →
    (∀ v, (occurrences (fun j => (kept j).toFinset) v).card ≤ 4*M/n) →
    8 * incidencesAtOverlongRows rows (4*M/p) ≤ M →
    8 * cyclicIncidencesAtHighDegreeLabels rows k (4*M/n) ≤ M →
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 4 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  dsimp only
  intro lengthCap degreeCap rowsFew labelsFew
  refine regularization_list_frozen_of_capped_cycle_remainder rows simple free hn hp dense long
    lengthCap degreeCap ?_
  have losses := capped_cycle_remainder_loss_le_overload_mass rows k
    (4*(∑ i, (rows i).length)/p) (4*(∑ i, (rows i).length)/n)
  omega

/-- At a selected exact indexed maximum, either side carries a quantified
overload or there is already a witness meeting both budgets and all four
starting-average caps. This holds in both bridge modes. -/
theorem exists_indexed_maximum_with_cycle_overload_or_frozen_witness {n p k : ℕ} (half : Bool)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < k) :
    ∃ rows : Fin p → List (Fin n), (∀ j, (rows j).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
        (∑ j, (other j).length) ≤ ∑ j, (rows j).length) ∧
      let M := ∑ i, (rows i).length
      M < 8 * incidencesAtOverlongRows rows (4*M/p) ∨
      M < 8 * cyclicIncidencesAtHighDegreeLabels rows k (4*M/n) ∨
      ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
        (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
        M ≤ 4 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨rows, simple, free, maximum, _, lengthCap, degreeCap⟩ :=
    exists_indexed_maximum_with_capped_cycle_remainder half hn hp positive
  obtain ⟨base, valid, legal, _, dense, long⟩ := localOrderExtremal_isDense n p k half hn hp
  have maximumMass := maximum base valid legal
  let M := ∑ i, (rows i).length
  refine ⟨rows, simple, free, maximum, ?_⟩
  by_cases manyRows : M < 8 * incidencesAtOverlongRows rows (4*M/p)
  · exact Or.inl manyRows
  by_cases manyLabels : M < 8 * cyclicIncidencesAtHighDegreeLabels rows k (4*M/n)
  · exact Or.inr (Or.inl manyLabels)
  exact Or.inr (Or.inr (regularization_list_frozen_of_small_cycle_overload_mass rows simple free hn hp
    (dense.trans maximumMass) (long.trans maximumMass) lengthCap degreeCap
    (Nat.le_of_not_gt manyRows) (Nat.le_of_not_gt manyLabels)))

end OnlineReachabilityPreservers
