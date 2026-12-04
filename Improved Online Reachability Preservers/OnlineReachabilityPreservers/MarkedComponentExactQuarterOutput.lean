import OnlineReachabilityPreservers.MarkedComponentRetainedOutput

/-! Use the exact retained fractions on both axes of the output-average
rectangle, including the rounding of each support budget. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Keep the exact product of the quarter-support fractions. -/
theorem restrictListPaths_quarter_exact {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    ∃ (A : Finset (Fin n)) (B : Finset (Fin p)), A.card ≤ n/4 ∧ B.card ≤ p/4 ∧
      (n/4)*(p/4)*(∑ i, (paths i).length) ≤ n*p*(∑ i : B, (restrictListPaths paths A B i).length) := by
  let marks (i : Fin p) := (paths i).toFinset
  have countVertices : (n/4)*(univ : Finset (Fin n)).card ≤ n*(n/4) := by
    simp [Nat.mul_comm]
  obtain ⟨A, _, vFit, vMass⟩ := trim_weights_ratio (univ : Finset (Fin n))
    (fun v => (occurrences marks v).card) (Nat.div_le_self n 4) countVertices
  have degreeMass : (∑ v, (occurrences marks v).card) = ∑ i, (paths i).length := by
    rw [sum_occurrences]
    exact sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))
  have massOnA : (∑ i, (marks i ∩ A).card) = ∑ v ∈ A, (occurrences marks v).card := by
    rw [← rectanglePaths_univ_rows_mass]
    let u := (univ : Finset (Fin p))
    have equal :
        (∑ i : u, (rectanglePaths marks A u i).card) = ∑ i ∈ u, (marks i ∩ A).card := by
      rw [Finset.sum_subtype u (fun _ => Iff.rfl)]
      exact sum_congr rfl fun i _ => by
        have cardEq := restrictListPath_length (simple i.val) A
        rw [← List.toFinset_card_of_nodup (restrictListPath_nodup (simple i.val) A)] at cardEq
        change (restrictListPaths paths A u i).toFinset.card = _ at cardEq
        rwa [restrictListPaths_toFinset] at cardEq
    simpa only [u] using equal.symm
  rw [degreeMass, ← massOnA] at vMass
  have countRows : (p/4)*(univ : Finset (Fin p)).card ≤ p*(p/4) := by
    simp [Nat.mul_comm]
  obtain ⟨B, _, iFit, iMass⟩ := trim_weights_ratio (univ : Finset (Fin p))
    (fun i => (marks i ∩ A).card) (Nat.div_le_self p 4) countRows
  have massOnB : (∑ i : B, (restrictListPaths paths A B i).length) = ∑ i ∈ B, (marks i ∩ A).card := by
    simp only [restrictListPaths, restrictListPath_length (simple _)]
    exact (Finset.sum_subtype B (fun _ => Iff.rfl) (fun i => (marks i ∩ A).card)).symm
  refine ⟨A, B, vFit, iFit, ?_⟩
  calc
    _ = (p/4)*((n/4)*(∑ i, (paths i).length)) := by ring
    _ ≤ (p/4)*(n*(∑ i, (marks i ∩ A).card)) := Nat.mul_le_mul_left _ vMass
    _ = n*((p/4)*(∑ i, (marks i ∩ A).card)) := by ring
    _ ≤ n*(p*(∑ i ∈ B, (marks i ∩ A).card)) := Nat.mul_le_mul_left _ iMass
    _ = _ := by rw [← massOnB, Nat.mul_assoc]

/-- In the dense branch, the exact rounded quarters suffice for
a uniform factor of 396 after the half-mass and peeling losses. -/
theorem quarterProduct_retention_ratio {n p : ℕ} (hn : 196 ≤ n) (hp : 196 ≤ p) :
    24*(n*p) ≤ 396*((n/4)*(p/4)) := by
  have nv : 49*n ≤ 199*(n/4) := by omega
  have pr : 49*p ≤ 199*(p/4) := by omega
  apply Nat.le_of_mul_le_mul_left (c := 2401) _ (by decide)
  calc
    _ = 24*((49*n)*(49*p)) := by ring
    _ ≤ 24*((199*(n/4))*(199*(p/4))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul nv pr)
    _ = (24*199*199)*((n/4)*(p/4)) := by ring
    _ ≤ _ := by
      have numbers : 24*199*199 ≤ 2401*396 := by decide
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((n/4)*(p/4)) numbers

theorem quarterProduct_retention_of_mass {n p K M m T : ℕ}
    (hn : 196 ≤ n) (hp : 196 ≤ p)
    (kept : M ≤ 2*K)
    (selected : (n/4)*(p/4)*K ≤ n*p*m)
    (peeled : m ≤ 12*T) :
    M ≤ 396*T := by
  let P := (n/4)*(p/4)
  let Q := n*p
  have positive : 0 < P := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left (c := P) _ positive
  calc
    _ ≤ P*(2*K) := Nat.mul_le_mul_left _ kept
    _ = 2*(P*K) := by ring
    _ ≤ 2*(Q*m) := Nat.mul_le_mul_left _ selected
    _ ≤ 2*(Q*(12*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ peeled)
    _ = (24*Q)*T := by ring
    _ ≤ (396*P)*T := Nat.mul_le_mul_right _ (quarterProduct_retention_ratio hn hp)
    _ = _ := by ring

/-- The exact support product gives a rounded-up lower bound on the
mass of each selected rectangle. -/
theorem quarterProduct_lower_mass {n p K m : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (selected : (n/4)*(p/4)*K ≤ n*p*m) :
    ((n/4)*(p/4)*K + n*p - 1)/(n*p) ≤ m := by
  let Q := n*p
  let S := (n/4)*(p/4)*K
  have positive : 0 < Q := Nat.mul_pos hn hp
  change S ≤ Q*m at selected
  have before : S+Q-1 < (m+1)*Q := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm m Q]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr before)

/-- The integer lower bound on the mass of a rectangle selected
using the exact quarter fractions. -/
def quarterProductLowerMass (n p K : ℕ) : ℕ :=
  ((n/4)*(p/4)*K + n*p - 1)/(n*p)

/-- Test the local component sizes at splitting widths guaranteed by
the exact fraction of mass retained on both axes. -/
def markedComponentExactQuarterOutputRoom {n p : ℕ} (paths : Fin p → List (Fin n)) (k : ℕ) : Prop :=
  let K := ∑ i, (paths i).length
  let t := quarterProductLowerMass n p K
  markedComponentRoomAt paths k (2*t/n) (2*t/p)

/-- A dense original family retaining at least half its mass has
an exact-quarter rectangle with at least one thirty-third of the input mass. -/
theorem restrictListPaths_quarter_exact_dense {n p M : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (high : 392*max n p < M) :
    ∃ (A : Finset (Fin n)) (B : Finset (Fin p)), A.card ≤ n/4 ∧ B.card ≤ p/4 ∧
      let m := ∑ i : B, (restrictListPaths paths A B i).length
      (n/4)*(p/4)*(∑ i, (paths i).length) ≤ n*p*m ∧ M ≤ 33*m := by
  let K := ∑ i, (paths i).length
  have count (i : Fin p) : (paths i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (simple i)]
    simpa only [Fintype.card_fin] using card_le_univ (paths i).toFinset
  have total : K ≤ p*n := (sum_le_sum (fun i _ => count i)).trans_eq (by simp)
  have doubled : M ≤ 2*(p*n) := retained.trans (Nat.mul_le_mul_left _ total)
  have largeN : 196 ≤ n := by
    by_contra! small
    have v := le_max_right n p
    have bound : 2*(p*n) ≤ 392*p := calc
      _ = (2*p)*n := by ring
      _ ≤ (2*p)*196 := Nat.mul_le_mul_left _ small.le
      _ = _ := by ring
    omega
  have largeP : 196 ≤ p := by
    by_contra! small
    have v := le_max_left n p
    have bound : 2*(p*n) ≤ 392*n := calc
      _ = (2*n)*p := by ring
      _ ≤ (2*n)*196 := Nat.mul_le_mul_left _ small.le
      _ = _ := by ring
    omega
  obtain ⟨A, B, aFit, bFit, selected⟩ := restrictListPaths_quarter_exact paths simple
  let m := ∑ i : B, (restrictListPaths paths A B i).length
  have ratio := quarterProduct_retention_ratio largeN largeP
  let P := (n/4)*(p/4)
  let Q := n*p
  have positive : 0 < P := Nat.mul_pos (by omega) (by omega)
  have smallRatio : 2*Q ≤ 33*P := by
    change 24*Q ≤ 396*P at ratio
    omega
  refine ⟨A, B, aFit, bFit, selected, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := P) _ positive
  calc
    _ ≤ P*(2*K) := Nat.mul_le_mul_left _ retained
    _ = 2*(P*K) := by ring
    _ ≤ 2*(Q*m) := Nat.mul_le_mul_left _ selected
    _ = (2*Q)*m := by ring
    _ ≤ (33*P)*m := Nat.mul_le_mul_right _ smallRatio
    _ = _ := by ring

/-- Restriction to a supported rectangle cannot increase the total
length of simple rows. -/
theorem restrictListPaths_total_length_le {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (A : Finset (Fin n)) (B : Finset (Fin p)) :
    (∑ i : B, (restrictListPaths paths A B i).length) ≤ ∑ i, (paths i).length := by
  let quarter := restrictListPaths paths A B
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  have mass : (∑ i : B, (quarter i).length) =
      ∑ i : B, (rectanglePaths (fun j => (paths j).toFinset) A B i).card := by
    apply sum_congr rfl
    intro i _
    rw [← List.toFinset_card_of_nodup (quarterSimple i), restrictListPaths_toFinset]
  change (∑ i : B, (quarter i).length) ≤ _
  rw [mass]
  simpa only [List.toFinset_card_of_nodup (simple _)] using
    rectanglePaths_mass_le (fun j => (paths j).toFinset) A B

/-- Exact quarter fractions improve both the guaranteed reference widths
and the mass retained after peeling. -/
theorem regularization_list_output_average_of_retained_exact_quarters
    {n p k M : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (upper : (∑ i, (paths i).length) ≤ M)
    (room : 392*max n p < M → markedComponentExactQuarterOutputRoom paths k) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 396*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  by_cases low : M ≤ 392*max n p
  · obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
      regularization_list_output_average_of_linear_mass (k := k) half hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, by omega, bound, caps⟩
  let K := ∑ i, (paths i).length
  obtain ⟨A, B, aFit, bFit, selected, lower⟩ :=
    restrictListPaths_quarter_exact_dense paths simple retained (Nat.lt_of_not_ge low)
  let quarter := restrictListPaths paths A B
  let m := ∑ i : B, (quarter i).length
  have lowerMass : quarterProductLowerMass n p K ≤ m :=
    quarterProduct_lower_mass hn hp selected
  have widths := Nat.mul_le_mul_left 2 lowerMass
  have onRectangle := markedComponentQuarterRoom_of_roomAt A B
    (room (Nat.lt_of_not_ge low)) (Nat.div_le_div_right widths) (Nat.div_le_div_right widths)
  have upperQuarter : m ≤ M := (restrictListPaths_total_length_le paths simple A B).trans upper
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, keep, bound, caps⟩ :=
    regularization_list_output_average_of_marked_component_rectangle
      paths simple allowed hn hp A B aFit bFit onRectangle
  change m ≤ 12*(∑ i, (clean i).length) at keep
  change M ≤ 33*m at lower
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanAllowed, by omega,
    bound.trans upperQuarter, caps⟩

/-- The exact-quarter guarantee also gives distinct nonempty output
from distinct nonempty input and a supplied sublist repair. -/
theorem regularization_literal_output_average_of_retained_exact_quarters
    {n p k : ℕ} {half : Bool} (paths kept : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (retained : (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length))
    (room : 392*max n p < (∑ i, (paths i).length) → markedComponentExactQuarterOutputRoom kept k) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 7128*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  have keptSimple (i) := (sub i).nodup (valid i).2
  have keptAllowed := localOrderAdmissible_of_sublist (fun i => (valid i).2) sub allowed
  have upper : (∑ i, (kept i).length) ≤ ∑ i, (paths i).length :=
    sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, keep, bound, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (retention := 396)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense
      (fun long => regularization_list_output_average_of_retained_exact_quarters
        kept keptSimple keptAllowed hn hp dense long retained upper room)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, keep, bound, caps⟩

end OnlineReachabilityPreservers
