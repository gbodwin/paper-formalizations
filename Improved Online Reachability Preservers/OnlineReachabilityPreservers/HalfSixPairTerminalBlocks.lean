import OnlineReachabilityPreservers.HalfSixLowIncidencePruning

/-! Reduce a dense terminal-incidence problem to connected ordered support
with neither a proper single-endpoint cut nor a proper pair cut. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

private def paidCutScore (a b : ℤ) (n p m : ℕ) : ℤ :=
  (m : ℤ) - 2 * ((n : ℤ) + p - 2) - a * ((n - 2 : ℕ) : ℤ) - b * ((p - 2 : ℕ) : ℤ)

private def terminalCutScore (a b : ℤ) (n p m : ℕ) : ℤ :=
  if n + p ≤ 2 then 0 else paidCutScore a b n p m

/-- The slack from a proper single-endpoint cut pays for dropping all edge-only branches. -/
private theorem terminalCutScore_le_sum_single_cut {C : Type*} (s : Finset C)
    (nodes rows mass : C → ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n p m : ℕ}
    (proper : 2 ≤ s.card) (parentLarge : 3 ≤ n + p)
    (pos : ∀ c ∈ s, 0 < nodes c ∧ 0 < rows c)
    (oneEdge : ∀ c ∈ s, nodes c = 1 → rows c = 1 → mass c ≤ 1)
    (nDebit : (∑ c ∈ s, (nodes c - 2)) ≤ n - 2)
    (pDebit : (∑ c ∈ s, (rows c - 2)) ≤ p - 2)
    (totalDebit : (∑ c ∈ s, (nodes c + rows c - 1)) ≤ n + p - 1)
    (massCover : m ≤ ∑ c ∈ s, mass c) :
    terminalCutScore a b n p m ≤ ∑ c ∈ s, terminalCutScore a b (nodes c) (rows c) (mass c) := by
  classical
  have nDebitZ : (∑ c ∈ s, ((nodes c - 2 : ℕ) : ℤ)) ≤ ((n - 2 : ℕ) : ℤ) := by exact_mod_cast nDebit
  have pDebitZ : (∑ c ∈ s, ((rows c - 2 : ℕ) : ℤ)) ≤ ((p - 2 : ℕ) : ℤ) := by exact_mod_cast pDebit
  have massCoverZ : (m : ℤ) ≤ ∑ c ∈ s, (mass c : ℤ) := by exact_mod_cast massCover
  have properZ : (2 : ℤ) ≤ (s.card : ℤ) := by exact_mod_cast proper
  have totalDebitZ : (∑ c ∈ s, (((nodes c + rows c - 1 : ℕ)) : ℤ)) ≤ (n : ℤ) + p - 1 := by
    have lifted : (∑ c ∈ s, (((nodes c + rows c - 1 : ℕ)) : ℤ)) ≤ ((n + p - 1 : ℕ) : ℤ) := by
      exact_mod_cast totalDebit
    rw [Nat.cast_sub (by omega : 1 ≤ n + p), Nat.cast_add] at lifted
    exact lifted
  have ones : (∑ _c ∈ s, (1 : ℤ)) = (s.card : ℤ) := by simp
  have totalSize : (∑ c ∈ s, ((nodes c : ℤ) + rows c - 2)) ≤ (n : ℤ) + p - 1 - s.card := by
    have eq : (∑ c ∈ s, ((nodes c : ℤ) + rows c - 2)) =
        (∑ c ∈ s, ((nodes c + rows c - 1 : ℕ) : ℤ)) - s.card := by
      rw [← ones, ← sum_sub_distrib]
      apply sum_congr rfl
      intro c on
      rw [Nat.cast_sub (by have := pos c on; omega : 1 ≤ nodes c + rows c), Nat.cast_add]
      omega
    rw [eq]
    exact sub_le_sub_right totalDebitZ _
  have weightedN := mul_le_mul_of_nonneg_left nDebitZ ha
  have weightedP := mul_le_mul_of_nonneg_left pDebitZ hb
  have pay (c) (on : c ∈ s) : paidCutScore a b (nodes c) (rows c) (mass c) - 1 ≤
      terminalCutScore a b (nodes c) (rows c) (mass c) := by
    unfold terminalCutScore
    split
    · rename_i small
      obtain ⟨posN, posP⟩ := pos c on
      have eqN : nodes c = 1 := by omega
      have eqP : rows c = 1 := by omega
      simp [paidCutScore, eqN, eqP]
      exact_mod_cast oneEdge c on eqN eqP
    · omega
  calc
    terminalCutScore a b n p m ≤ ∑ c ∈ s, (paidCutScore a b (nodes c) (rows c) (mass c) - 1) := by
      unfold terminalCutScore paidCutScore
      simp only [show ¬ n + p ≤ 2 by omega, ↓reduceIte]
      rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
        sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ones]
      linarith only [massCoverZ, totalSize, properZ, weightedN, weightedP]
    _ ≤ _ := sum_le_sum pay

/-- Double cuts use the exact total debit and need no edge-branch payment. -/
private theorem terminalCutScore_le_sum_pair_cut {C : Type*} (s : Finset C)
    (nodes rows mass : C → ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n p m : ℕ}
    (parentLarge : 3 ≤ n + p) (large : ∀ c ∈ s, 3 ≤ nodes c + rows c)
    (nDebit : (∑ c ∈ s, (nodes c - 2)) ≤ n - 2)
    (pDebit : (∑ c ∈ s, (rows c - 2)) ≤ p - 2)
    (totalDebit : (∑ c ∈ s, (nodes c + rows c - 2)) ≤ n + p - 2)
    (massCover : m ≤ ∑ c ∈ s, mass c) :
    terminalCutScore a b n p m ≤ ∑ c ∈ s, terminalCutScore a b (nodes c) (rows c) (mass c) := by
  classical
  have nDebitZ : (∑ c ∈ s, ((nodes c - 2 : ℕ) : ℤ)) ≤ ((n - 2 : ℕ) : ℤ) := by exact_mod_cast nDebit
  have pDebitZ : (∑ c ∈ s, ((rows c - 2 : ℕ) : ℤ)) ≤ ((p - 2 : ℕ) : ℤ) := by exact_mod_cast pDebit
  have massCoverZ : (m : ℤ) ≤ ∑ c ∈ s, (mass c : ℤ) := by exact_mod_cast massCover
  have totalSize : (∑ c ∈ s, ((nodes c : ℤ) + rows c - 2)) ≤ (n : ℤ) + p - 2 := by
    have lifted : (∑ c ∈ s, ((nodes c + rows c - 2 : ℕ) : ℤ)) ≤ ((n + p - 2 : ℕ) : ℤ) := by
      exact_mod_cast totalDebit
    rw [Nat.cast_sub (by omega : 2 ≤ n + p), Nat.cast_add] at lifted
    refine le_trans (le_of_eq (sum_congr rfl ?_)) lifted
    intro c on
    rw [Nat.cast_sub (by have := large c on; omega : 2 ≤ nodes c + rows c), Nat.cast_add]
    norm_num
  have weightedN := mul_le_mul_of_nonneg_left nDebitZ ha
  have weightedP := mul_le_mul_of_nonneg_left pDebitZ hb
  have exactScore (c : C) (on : c ∈ s) :
      terminalCutScore a b (nodes c) (rows c) (mass c) = paidCutScore a b (nodes c) (rows c) (mass c) := by
    simp [terminalCutScore, show ¬ nodes c + rows c ≤ 2 by have := large c on; omega]
  calc
    terminalCutScore a b n p m ≤ ∑ c ∈ s, paidCutScore a b (nodes c) (rows c) (mass c) := by
      unfold terminalCutScore paidCutScore
      simp only [show ¬ n + p ≤ 2 by omega, ↓reduceIte]
      rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      linarith only [massCoverZ, totalSize, weightedN, weightedP]
    _ = _ := (sum_congr rfl exactScore).symm

private theorem exists_positive_incidencePairBranch {n p : ℕ} (paths : Fin p → List (Fin n))
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : Fin p ⊕ Fin n} (uv : u ≠ v)
    (proper : 2 ≤ (incidencePairResidualComponents paths u v).card)
    (positive : 0 < terminalCutScore a b n p (pieceIncidences paths univ).card) :
    ∃ c ∈ incidencePairResidualComponents paths u v,
      0 < terminalCutScore a b (incidencePairBranchVertices paths u v c).card
        (incidencePairBranchRows paths u v c).card (pieceIncidences (incidencePairBranchPaths paths u v c) univ).card := by
  classical
  let s := incidencePairResidualComponents paths u v
  let nodes c := (incidencePairBranchVertices paths u v c).card
  let rows c := (incidencePairBranchRows paths u v c).card
  let mass c := (pieceIncidences (incidencePairBranchPaths paths u v c) univ).card
  have largeParent : 3 ≤ n + p := by
    unfold terminalCutScore at positive
    split at positive <;> omega
  have children c (selected : c ∈ s) : 3 ≤ nodes c + rows c := by
    simpa only [nodes, rows, add_comm] using incidencePairBranch_endpoint_count_ge_three paths uv selected
  have total : (∑ c ∈ s, (nodes c + rows c - 2)) ≤ n + p - 2 := by
    simpa only [nodes, rows, add_comm] using (incidencePairBranch_total_debit paths uv).le
  have debit := incidencePairBranch_debits paths u v
  have massCover := incidencePairBranch_mass_cover paths u v (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) proper))
  have sumPositive := lt_of_lt_of_le positive
    (terminalCutScore_le_sum_pair_cut s nodes rows mass ha hb largeParent children debit.2 debit.1 total massCover)
  by_contra! nonpositive
  exact (not_lt_of_ge (sum_nonpos nonpositive)) sumPositive

private theorem cutMass_dims {V I : Type*} [Fintype V] [Fintype I] {paths : I → List V}
    (positive : 0 < ∑ i, (paths i).length) : 0 < Fintype.card V ∧ 0 < Fintype.card I := by
  classical
  have row : ∃ i, (paths i).length ≠ 0 := by
    by_contra! empty
    simp [empty] at positive
  obtain ⟨i, on⟩ := row
  cases path : paths i with
  | nil => simp [path] at on
  | cons v rest => exact ⟨Fintype.card_pos_iff.mpr ⟨v⟩, Fintype.card_pos_iff.mpr ⟨i⟩⟩

private theorem cutMass_le_one {V I : Type*} [Fintype V] [Fintype I] (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) (vertices : Fintype.card V = 1) (rows : Fintype.card I = 1) :
    (∑ i, (paths i).length) ≤ 1 := by
  classical
  have cap i : (paths i).length ≤ 1 := by
    rw [← List.toFinset_card_of_nodup (simple i)]
    exact (card_le_univ _).trans_eq vertices
  simpa [rows] using (sum_le_sum (fun i _ => cap i) : (∑ i, (paths i).length) ≤ ∑ _i : I, 1)

private theorem sum_nat_cut_debit_twice {C : Type*} (s : Finset C) (sizes : C → ℕ) (budget : ℕ)
    (once : (∑ c ∈ s, (sizes c - 1)) ≤ budget - 1) :
    (∑ c ∈ s, (sizes c - 2)) ≤ budget - 2 := by
  classical
  have leSum : (∑ c ∈ s, (sizes c - 2)) ≤ (∑ c ∈ s, (sizes c - 1)) - 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s absent ih =>
      simp only [sum_insert absent] at once ⊢
      have support : (∑ c ∈ s, (sizes c - 1)) ≤ budget - 1 := by omega
      have next := ih support
      omega
  omega

private theorem exists_positive_single_cut_score {C : Type*} [Fintype C]
    (nodes rows mass : C → ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n p m : ℕ}
    (positive : 0 < terminalCutScore a b n p m)
    (proper : ∃ c d, c ≠ d ∧ 0 < mass c ∧ 0 < mass d)
    (pos : ∀ c, 0 < mass c → 0 < nodes c ∧ 0 < rows c)
    (oneEdge : ∀ c, nodes c = 1 → rows c = 1 → mass c ≤ 1)
    (nDebit : (∑ c, (nodes c - 1)) ≤ n - 1)
    (pDebit : (∑ c, (rows c - 1)) ≤ p - 1)
    (massEq : (∑ c, mass c) = m)
    (excess : (m : ℤ) - n - p + 1 ≤ ∑ c with 0 < mass c, ((mass c : ℤ) - nodes c - rows c + 1)) :
    ∃ c, 0 < mass c ∧ 0 < terminalCutScore a b (nodes c) (rows c) (mass c) := by
  classical
  let s := univ.filter fun c => 0 < mass c
  have belongs (c) : c ∈ s ↔ 0 < mass c := by simp [s]
  have properS : 2 ≤ s.card := by
    obtain ⟨c, d, diff, cp, dp⟩ := proper
    exact one_lt_card.mpr ⟨c, (belongs c).mpr cp, d, (belongs d).mpr dp, diff⟩
  have parentLarge : 3 ≤ n + p := by
    unfold terminalCutScore at positive
    split at positive <;> omega
  have massS : (∑ c ∈ s, mass c) = m := by
    rw [← massEq, show s = univ.filter (0 < mass ·) from rfl, sum_filter]
    apply sum_congr rfl
    intro c _
    split <;> omega
  have massSZ : (∑ c ∈ s, (mass c : ℤ)) = (m : ℤ) := by exact_mod_cast massS
  have endpointS : (∑ c ∈ s, (nodes c + rows c - 1)) ≤ n + p - 1 := by
    have intSum : (∑ c ∈ s, ((nodes c + rows c - 1 : ℕ) : ℤ)) =
        ∑ c ∈ s, ((nodes c : ℤ) + rows c - 1) := by
      apply sum_congr rfl
      intro c on
      obtain ⟨hn, hp⟩ := pos c ((belongs c).mp on)
      rw [Nat.cast_sub (by omega : 1 ≤ nodes c + rows c), Nat.cast_add]
      norm_num
    have bound : (∑ c ∈ s, ((nodes c : ℤ) + rows c - 1)) ≤ (n : ℤ) + p - 1 := by
      change (m : ℤ) - n - p + 1 ≤ ∑ c ∈ s, ((mass c : ℤ) - nodes c - rows c + 1) at excess
      have rewritten : (∑ c ∈ s, ((mass c : ℤ) - nodes c - rows c + 1)) =
          (∑ c ∈ s, (mass c : ℤ)) - ∑ c ∈ s, ((nodes c : ℤ) + rows c - 1) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro c _
        ring
      rw [rewritten, massSZ] at excess
      omega
    have asCast : (∑ c ∈ s, ((nodes c + rows c - 1 : ℕ) : ℤ)) ≤ ((n + p - 1 : ℕ) : ℤ) := by
      rw [intSum, Nat.cast_sub (by omega : 1 ≤ n + p), Nat.cast_add]
      simpa using bound
    exact_mod_cast asCast
  have nOnce := (sum_le_sum_of_subset (f := fun c => nodes c - 1) (subset_univ s)).trans nDebit
  have pOnce := (sum_le_sum_of_subset (f := fun c => rows c - 1) (subset_univ s)).trans pDebit
  have keep := terminalCutScore_le_sum_single_cut s nodes rows mass ha hb properS parentLarge
    (fun c on => pos c ((belongs c).mp on)) (fun c _ => oneEdge c)
    (sum_nat_cut_debit_twice s nodes n nOnce) (sum_nat_cut_debit_twice s rows p pOnce) endpointS massS.ge
  by_contra! nonpos
  exact (not_lt_of_ge (sum_nonpos fun c on => nonpos c ((belongs c).mp on))) (positive.trans_le keep)

noncomputable local instance {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Fintype (pathIncidenceGraph paths).ConnectedComponent := by
  classical
  exact inferInstance

private theorem exists_positive_incidenceRowCutBranch {n p : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (connected : (pathIncidenceGraph paths).Connected)
    (r : Fin p) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (positive : 0 < terminalCutScore a b n p (∑ i, (paths i).length))
    (proper : ∃ c d : (pathIncidenceGraph (omitIncidenceRow paths r)).ConnectedComponent,
      c ≠ d ∧ (Sum.inl r : Fin p ⊕ Fin n) ∉ c.supp ∧ (Sum.inl r : Fin p ⊕ Fin n) ∉ d.supp) :
    ∃ c, 0 < ∑ i, (incidenceRowCutBranchPaths paths r c i).length ∧
      0 < terminalCutScore a b (incidenceComponentVertices (omitIncidenceRow paths r) c).card
        (incidenceRowCutBranchRows paths r c).card (∑ i, (incidenceRowCutBranchPaths paths r c i).length) := by
  classical
  let branches := incidenceRowCutBranchPaths paths r
  let nodes c := (incidenceComponentVertices (omitIncidenceRow paths r) c).card
  let rows c := (incidenceRowCutBranchRows paths r c).card
  let mass c := ∑ i, (branches c i).length
  have properMass : ∃ c d, c ≠ d ∧ 0 < mass c ∧ 0 < mass d := by
    obtain ⟨c, d, different, hc, hd⟩ := proper
    exact ⟨c, d, different, incidenceRowCutBranch_mass_positive connected r c hc,
      incidenceRowCutBranch_mass_positive connected r d hd⟩
  have pos c (cp : 0 < mass c) : 0 < nodes c ∧ 0 < rows c := by
    simpa only [Fintype.card_coe, nodes, rows] using cutMass_dims cp
  have oneEdge c (hn : nodes c = 1) (hp : rows c = 1) : mass c ≤ 1 := by
    exact cutMass_le_one (branches c) (fun i => restrictListPath_nodup (simple i.val) _)
      (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe])
  have debit := incidenceRowCutBranch_debited_budgets paths r simple
  exact exists_positive_single_cut_score nodes rows mass ha hb positive properMass pos oneEdge
    debit.1 debit.2 (incidenceRowCutBranch_accounting paths r simple).2.2
    (incidenceRowCutBranch_excess paths r simple)

private theorem exists_positive_incidenceVertexCutBranch {n p : ℕ} {paths : Fin p → List (Fin n)}
    (simple : ∀ i, (paths i).Nodup) (connected : (pathIncidenceGraph paths).Connected)
    (v : Fin n) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (positive : 0 < terminalCutScore a b n p (∑ i, (paths i).length))
    (proper : ∃ c d : (pathIncidenceGraph (omitIncidenceVertex paths v)).ConnectedComponent,
      c ≠ d ∧ (Sum.inr v : Fin p ⊕ Fin n) ∉ c.supp ∧ (Sum.inr v : Fin p ⊕ Fin n) ∉ d.supp) :
    ∃ c, 0 < ∑ i, (incidenceVertexCutBranchPaths paths v c i).length ∧
      0 < terminalCutScore a b (incidenceVertexCutBranchVertices paths v c).card
        (incidenceComponentRows (omitIncidenceVertex paths v) c).card (∑ i, (incidenceVertexCutBranchPaths paths v c i).length) := by
  classical
  let branches := incidenceVertexCutBranchPaths paths v
  let nodes c := (incidenceVertexCutBranchVertices paths v c).card
  let rows c := (incidenceComponentRows (omitIncidenceVertex paths v) c).card
  let mass c := ∑ i, (branches c i).length
  have properMass : ∃ c d, c ≠ d ∧ 0 < mass c ∧ 0 < mass d := by
    obtain ⟨c, d, different, hc, hd⟩ := proper
    exact ⟨c, d, different, incidenceVertexCutBranch_mass_positive connected v c hc,
      incidenceVertexCutBranch_mass_positive connected v d hd⟩
  have pos c (cp : 0 < mass c) : 0 < nodes c ∧ 0 < rows c := by
    simpa only [Fintype.card_coe, nodes, rows] using cutMass_dims cp
  have oneEdge c (hn : nodes c = 1) (hp : rows c = 1) : mass c ≤ 1 := by
    exact cutMass_le_one (branches c) (fun i => restrictListPath_nodup (simple i.val) _)
      (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe])
  have debit := incidenceVertexCutBranch_debited_budgets paths v simple
  exact exists_positive_single_cut_score nodes rows mass ha hb positive properMass pos oneEdge
    debit.1 debit.2 (incidenceVertexCutBranch_accounting paths v simple).2.2
    (incidenceVertexCutBranch_excess paths v simple)

local notation "Before" => SourceAudit.BeforeIn

private theorem restrictedCutMass_le {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (A : Finset (Fin n)) (B : Finset (Fin p)) :
    (∑ i, (restrictListPaths paths A B i).length) ≤ ∑ i, (paths i).length := by
  classical
  rw [incidence_mass_restrict_rectangle paths simple A B, ← pieceIncidences_card simple univ]
  exact card_filter_le _ _

private theorem positive_cut_score_dimensions {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n p m : ℕ}
    (positive : 0 < terminalCutScore a b n p m) : 3 ≤ n + p ∧ 0 < m := by
  unfold terminalCutScore at positive
  split at positive
  · omega
  · rename_i large
    have nonnegN : 0 ≤ a * ((n - 2 : ℕ) : ℤ) := mul_nonneg ha (by positivity)
    have nonnegP : 0 ≤ b * ((p - 2 : ℕ) : ℤ) := mul_nonneg hb (by positivity)
    unfold paidCutScore at positive
    omega

private theorem exists_pair_cover_of_card_at_most_two {A : Type*} [DecidableEq A] [Nontrivial A]
    (s : Finset A) (small : s.card ≤ 2) : ∃ a b, a ≠ b ∧ s ⊆ {a, b} := by
  by_cases two : s.card = 2
  · obtain ⟨a, b, diff, rfl⟩ := card_eq_two.mp two
    exact ⟨a, b, diff, Subset.rfl⟩
  by_cases one : s.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp one
    obtain ⟨b, diff⟩ := exists_ne a
    exact ⟨a, b, diff.symm, by simp⟩
  have empty : s = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨a, b, diff⟩ := exists_pair_ne A
  exact ⟨a, b, diff, by simp [empty]⟩

private theorem no_reach_after_delete_pair_cover {A : Type*} {G : SimpleGraph A}
    {u v x y : A} (xy : x ≠ y) (neighbors : ∀ ⦃z⦄, G.Adj x z → z = u ∨ z = v) :
    ¬ ((G.deleteIncidenceSet v).deleteIncidenceSet u).Reachable x y := by
  rintro ⟨walk⟩
  cases walk with
  | nil => exact xy rfl
  | cons edge tail =>
    obtain ⟨step, -, awayU⟩ := SimpleGraph.deleteIncidenceSet_adj.mp edge
    obtain ⟨original, -, awayV⟩ := SimpleGraph.deleteIncidenceSet_adj.mp step
    exact (neighbors original).elim awayU awayV

/-- With at least two rows and labels, lack of a proper pair cut forces each row to use at least three labels. -/
theorem card_path_ge_three_of_no_proper_incidence_pair_cut {n p : ℕ} {paths : Fin p → List (Fin n)}
    (hn : 2 ≤ n) (hp : 2 ≤ p) (noCut : ¬ HasProperIncidencePairCut paths) (i : Fin p) :
    3 ≤ (paths i).toFinset.card := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  by_contra! small
  obtain ⟨u, v, uv, cover⟩ := exists_pair_cover_of_card_at_most_two (paths i).toFinset (by omega)
  obtain ⟨j, ji⟩ := exists_ne i
  have route := reachable_omitIncidencePair_of_no_proper_cut noCut (u := .inr u) (v := .inr v)
    (x := .inl i) (y := .inl j) (by simpa) (by simp) (by simp) (by simp) (by simp)
  simp only [omitIncidencePair, pathIncidenceGraph_omitEndpoint] at route
  refine no_reach_after_delete_pair_cover (fun same => ji (Sum.inl.inj same).symm) ?_ route
  rintro (a | a) edge
  · exact False.elim edge
  · simpa using cover (List.mem_toFinset.mpr edge)

/-- With at least two rows and labels, lack of a proper pair cut forces each label to occur in at least three rows. -/
theorem card_incident_rows_ge_three_of_no_proper_incidence_pair_cut {n p : ℕ} {paths : Fin p → List (Fin n)}
    (hn : 2 ≤ n) (hp : 2 ≤ p) (noCut : ¬ HasProperIncidencePairCut paths) (j : Fin n) :
    3 ≤ (univ.filter fun i => j ∈ paths i).card := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  by_contra! small
  obtain ⟨u, v, uv, cover⟩ := exists_pair_cover_of_card_at_most_two (univ.filter fun i => j ∈ paths i) (by omega)
  obtain ⟨k, kj⟩ := exists_ne j
  have route := reachable_omitIncidencePair_of_no_proper_cut noCut (u := .inl u) (v := .inl v)
    (x := .inr j) (y := .inr k) (by simpa) (by simp) (by simp) (by simp) (by simp)
  simp only [omitIncidencePair, pathIncidenceGraph_omitEndpoint] at route
  refine no_reach_after_delete_pair_cover (fun same => kj (Sum.inr.inj same).symm) ?_ route
  rintro (a | a) edge
  · simpa using cover (mem_filter.mpr ⟨mem_univ a, edge⟩)
  · exact False.elim edge

/-- The terminal blocks for the two-endpoint reduction. -/
def OrderedIncidenceFamily.IsPairTerminal (F : OrderedIncidenceFamily) (k : ℕ) : Prop :=
  F.IsTerminal k ∧ ¬ HasProperIncidencePairCut F.paths

/-- Both sides of a pair-terminal block have at least three endpoints. -/
theorem OrderedIncidenceFamily.IsPairTerminal.dimensions {F : OrderedIncidenceFamily} {k : ℕ}
    (terminal : F.IsPairTerminal k) : 3 ≤ F.vertices ∧ 3 ≤ F.rows := by
  have nTwo := terminal.1.1
  have pTwo := terminal.1.2.1
  let i : Fin F.rows := ⟨0, by omega⟩
  let j : Fin F.vertices := ⟨0, by omega⟩
  have nCap : (F.paths i).toFinset.card ≤ F.vertices := by simpa using card_le_univ (F.paths i).toFinset
  have pCap : (univ.filter fun i => j ∈ F.paths i).card ≤ F.rows := by
    simpa using card_le_univ (univ.filter fun i => j ∈ F.paths i)
  exact ⟨(card_path_ge_three_of_no_proper_incidence_pair_cut nTwo pTwo terminal.2 i).trans nCap,
    (card_incident_rows_ge_three_of_no_proper_incidence_pair_cut nTwo pTwo terminal.2 j).trans pCap⟩

private theorem positive_cut_score_erase_label {a b : ℤ} {n p m m' degree : ℕ}
    (hn : 3 ≤ n) (hp : 2 ≤ p) (loss : m' + degree = m) (low : (degree : ℤ) ≤ a + 2)
    (positive : 0 < terminalCutScore a b n p m) : 0 < terminalCutScore a b (n - 1) p m' := by
  unfold terminalCutScore at positive ⊢
  simp only [show ¬ n + p ≤ 2 by omega, show ¬ n - 1 + p ≤ 2 by omega, ↓reduceIte] at positive ⊢
  unfold paidCutScore at positive ⊢
  have debit : (((n - 1) - 2 : ℕ) : ℤ) = ((n - 2 : ℕ) : ℤ) - 1 := by omega
  rw [debit, Nat.cast_sub (by omega : 1 ≤ n)]
  have mass : (m' : ℤ) + (degree : ℤ) = (m : ℤ) := by exact_mod_cast loss
  push_cast
  linarith only [low, positive, mass]

private theorem positive_cut_score_erase_row {a b : ℤ} {n p m m' degree : ℕ}
    (hn : 2 ≤ n) (hp : 3 ≤ p) (loss : m' + degree = m) (low : (degree : ℤ) ≤ b + 2)
    (positive : 0 < terminalCutScore a b n p m) : 0 < terminalCutScore a b n (p - 1) m' := by
  have swapped (n p m : ℕ) : terminalCutScore a b n p m = terminalCutScore b a p n m := by
    unfold terminalCutScore paidCutScore
    rw [Nat.add_comm n p]
    split <;> ring
  rw [swapped] at positive ⊢
  exact positive_cut_score_erase_label hp hn loss low positive

/-- Restrict to a pair-terminal block preserving the cut score and attaining
both degree floors. -/
private theorem exists_positive_score_pair_terminal (F : OrderedIncidenceFamily)
    {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (positive : 0 < terminalCutScore a b F.vertices F.rows F.mass) :
    ∃ J : OrderedIncidenceFamily, J.IsTerminal k ∧ ¬ HasProperIncidencePairCut J.paths ∧
      J.vertices ≤ F.vertices ∧ J.rows ≤ F.rows ∧ J.mass ≤ F.mass ∧
      0 < terminalCutScore a b J.vertices J.rows J.mass ∧
      (∀ v : Fin J.vertices, a + 3 ≤ ((univ.filter fun i => v ∈ J.paths i).card : ℤ)) ∧
      (∀ i : Fin J.rows, b + 3 ≤ ((J.paths i).length : ℤ)) := by
  classical
  let Result (G : OrderedIncidenceFamily) :=
    ∃ J : OrderedIncidenceFamily, J.IsTerminal k ∧ ¬ HasProperIncidencePairCut J.paths ∧
      J.vertices ≤ G.vertices ∧ J.rows ≤ G.rows ∧ J.mass ≤ G.mass ∧
      0 < terminalCutScore a b J.vertices J.rows J.mass ∧
      (∀ v : Fin J.vertices, a + 3 ≤ ((univ.filter fun i => v ∈ J.paths i).card : ℤ)) ∧
      (∀ i : Fin J.rows, b + 3 ≤ ((J.paths i).length : ℤ))
  change Result F
  induction F using (measure fun G : OrderedIncidenceFamily => G.vertices + G.rows + G.mass).wf.induction with
  | h F ih =>
    have descend (A : Finset (Fin F.vertices)) (B : Finset (Fin F.rows))
        (branchConnected : (pathIncidenceGraph (restrictListPaths F.paths A B)).Connected)
        (less : A.card + B.card + (∑ i, (restrictListPaths F.paths A B i).length) <
          F.vertices + F.rows + F.mass)
        (pos : 0 < terminalCutScore a b A.card B.card (∑ i, (restrictListPaths F.paths A B i).length)) : Result F := by
      let rows := restrictListPaths F.paths A B
      let G := relabelIncidenceFamily rows
      have boundsN : A.card ≤ F.vertices := by simpa using card_le_univ A
      have boundsP : B.card ≤ F.rows := by simpa using card_le_univ B
      have boundMass : (∑ i, (rows i).length) ≤ F.mass := restrictedCutMass_le F.paths simple A B
      obtain ⟨mass, simple', free'⟩ := relabelIncidenceFamily_spec rows
        (fun i => restrictListPath_nodup (simple i.val) A) (restrictListPaths_halfFree simple free A B)
      have dimsN : G.vertices = A.card := Fintype.card_coe _
      have dimsP : G.rows = B.card := Fintype.card_coe _
      have less' : G.vertices + G.rows + G.mass < F.vertices + F.rows + F.mass := by
        rwa [dimsN, dimsP, mass]
      have pos' : 0 < terminalCutScore a b G.vertices G.rows G.mass := by
        rwa [dimsN, dimsP, mass]
      obtain ⟨J, term, cut, vn, rn, mn, score, labelFloor, rowFloor⟩ := ih G less' simple' free'
        (pathIncidenceGraph_relabelListPathsFin_connected branchConnected) pos'
      exact ⟨J, term, cut, vn.trans (dimsN ▸ boundsN), rn.trans (dimsP ▸ boundsP),
        mn.trans (mass ▸ boundMass), score, labelFloor, rowFloor⟩
    by_cases single : HasProperIncidenceCut F.paths
    · rcases single with row | vertex
      · obtain ⟨r, cuts⟩ := row
        obtain ⟨c, cp, score⟩ := exists_positive_incidenceRowCutBranch simple connected r ha hb positive cuts
        let A := incidenceComponentVertices (omitIncidenceRow F.paths r) c
        let B := incidenceRowCutBranchRows F.paths r c
        have nv : A.card ≤ F.vertices := by simpa using card_le_univ A
        have np : B.card ≤ F.rows := by simpa using card_le_univ B
        obtain ⟨x, y, different, hx, hy⟩ := cuts
        have lm : (∑ i, (incidenceRowCutBranchPaths F.paths r c i).length) < F.mass := by
          by_cases eq : x = c
          · exact incidenceRowCutBranch_mass_lt F.paths simple connected r c y
              (fun same => different (eq.trans same.symm)) hy
          · exact incidenceRowCutBranch_mass_lt F.paths simple connected r c x eq hx
        exact descend A B (incidenceRowCutBranchPaths_connected F.paths r c
          (incidenceRowCutBranch_outside F.paths r c cp)) (by
            change A.card + B.card + (∑ i, (incidenceRowCutBranchPaths F.paths r c i).length) < _
            omega) score
      · obtain ⟨v, cuts⟩ := vertex
        obtain ⟨c, cp, score⟩ := exists_positive_incidenceVertexCutBranch simple connected v ha hb positive cuts
        let A := incidenceVertexCutBranchVertices F.paths v c
        let B := incidenceComponentRows (omitIncidenceVertex F.paths v) c
        have nv : A.card ≤ F.vertices := by simpa using card_le_univ A
        have np : B.card ≤ F.rows := by simpa using card_le_univ B
        obtain ⟨x, y, different, hx, hy⟩ := cuts
        have lm : (∑ i, (incidenceVertexCutBranchPaths F.paths v c i).length) < F.mass := by
          by_cases eq : x = c
          · exact incidenceVertexCutBranch_mass_lt F.paths simple connected v c y
              (fun same => different (eq.trans same.symm)) hy
          · exact incidenceVertexCutBranch_mass_lt F.paths simple connected v c x eq hx
        exact descend A B (incidenceVertexCutBranchPaths_connected F.paths v c
          (incidenceVertexCutBranch_outside F.paths v c cp)) (by
            change A.card + B.card + (∑ i, (incidenceVertexCutBranchPaths F.paths v c i).length) < _
            omega) score
    by_cases double : HasProperIncidencePairCut F.paths
    · obtain ⟨u, v, uv, proper⟩ := double
      have massEq : (pieceIncidences F.paths univ).card = F.mass := pieceIncidences_card simple univ
      have cs : 0 < terminalCutScore a b F.vertices F.rows (pieceIncidences F.paths univ).card := by
        rwa [massEq]
      obtain ⟨c, hc, score⟩ := exists_positive_incidencePairBranch F.paths ha hb uv proper cs
      let A := incidencePairBranchVertices F.paths u v c
      let B := incidencePairBranchRows F.paths u v c
      obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp proper
      have strict : B.card + A.card < F.rows + F.vertices := by
        by_cases eq : x = c
        · exact incidencePairBranch_endpoint_count_lt F.paths u v hy (fun same => diff (eq.trans same.symm))
        · exact incidencePairBranch_endpoint_count_lt F.paths u v hx eq
      have leMass : (∑ i, (restrictListPaths F.paths A B i).length) ≤ F.mass :=
        restrictedCutMass_le F.paths simple A B
      have eqMass : (pieceIncidences (incidencePairBranchPaths F.paths u v c) univ).card =
          ∑ i, (restrictListPaths F.paths A B i).length :=
        pieceIncidences_card (fun (i : B) => restrictListPath_nodup (simple i.val) A) univ
      rw [eqMass] at score
      exact descend A B (incidencePairBranch_connected single uv hc) (by omega) score
    obtain ⟨large, massPos⟩ := positive_cut_score_dimensions ha hb positive
    obtain ⟨hasN, hasP⟩ := cutMass_dims (paths := F.paths) massPos
    simp only [Fintype.card_fin] at hasN hasP
    obtain small | ⟨twoN, twoP⟩ := incidenceCutFree_dimensions F.paths hasN hasP single
    · omega
    have terminal : F.IsTerminal k := ⟨twoN, twoP, simple, free, connected, single⟩
    obtain ⟨threeN, threeP⟩ := OrderedIncidenceFamily.IsPairTerminal.dimensions (And.intro terminal double)
    by_cases labelFloor : ∀ v : Fin F.vertices, a + 3 ≤ ((univ.filter fun i => v ∈ F.paths i).card : ℤ)
    swap
    · push Not at labelFloor
      obtain ⟨v, low⟩ := labelFloor
      let A := univ.erase v
      let B : Finset (Fin F.rows) := univ
      have nDrop : A.card = F.vertices - 1 := by simp [A, card_erase_of_mem]
      have pKeep : B.card = F.rows := by simp [B]
      have loss := incidence_mass_after_removing_label F.paths simple v
      change (∑ i, (restrictListPaths F.paths A B i).length) +
        (univ.filter fun i => v ∈ F.paths i).card = F.mass at loss
      apply descend A B (incidence_connected_after_removing_label hasP single v)
      · omega
      · rw [nDrop, pKeep]
        exact positive_cut_score_erase_label threeN twoP loss (by omega) positive
    by_cases rowFloor : ∀ i : Fin F.rows, b + 3 ≤ ((F.paths i).length : ℤ)
    · exact ⟨F, terminal, double, le_rfl, le_rfl, le_rfl, positive, labelFloor, rowFloor⟩
    · push Not at rowFloor
      obtain ⟨r, low⟩ := rowFloor
      let A : Finset (Fin F.vertices) := univ
      let B := univ.erase r
      have nKeep : A.card = F.vertices := by simp [A]
      have pDrop : B.card = F.rows - 1 := by simp [B, card_erase_of_mem]
      have loss := incidence_mass_after_removing_row F.paths simple r
      change (∑ i, (restrictListPaths F.paths A B i).length) + (F.paths r).length = F.mass at loss
      apply descend A B (incidence_connected_after_removing_row hasN single r)
      · omega
      · rw [nKeep, pDrop]
        exact positive_cut_score_erase_row twoN threeP loss (by omega) positive

/-- A dense connected input has a pair-terminal block with degree floors
set by its two original averages. -/
theorem exists_compatible_pair_terminal_incidence_family_with_degree_floors (F : OrderedIncidenceFamily) {k : ℕ}
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (dense : 20 * max F.vertices F.rows < F.mass) :
    ∃ G : OrderedIncidenceFamily, G.IsPairTerminal k ∧
      G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧ 0 < G.mass ∧ G.mass ≤ F.mass ∧
      2 * F.mass * G.vertices ≤ 5 * G.mass * F.vertices ∧
      2 * F.mass * G.rows ≤ 5 * G.mass * F.rows ∧
      (∀ v : Fin G.vertices, 2 * F.mass / (5 * F.vertices) + 3 ≤ (univ.filter fun i => v ∈ G.paths i).card) ∧
      (∀ i : Fin G.rows, 2 * F.mass / (5 * F.rows) + 3 ≤ (G.paths i).length) := by
  have massPos : 0 < F.mass := by omega
  obtain ⟨nPos, pPos⟩ := cutMass_dims (paths := F.paths) massPos
  simp only [Fintype.card_fin] at nPos pPos
  let a := 2 * F.mass / (5 * F.vertices)
  let b := 2 * F.mass / (5 * F.rows)
  have aCast : 5 * (F.vertices : ℤ) * (a : ℤ) ≤ 2 * (F.mass : ℤ) := by
    exact_mod_cast (Nat.mul_div_le (2 * F.mass) (5 * F.vertices))
  have bCast : 5 * (F.rows : ℤ) * (b : ℤ) ≤ 2 * (F.mass : ℤ) := by
    exact_mod_cast (Nat.mul_div_le (2 * F.mass) (5 * F.rows))
  have maxCast : 20 * ((max F.vertices F.rows : ℕ) : ℤ) < (F.mass : ℤ) := by exact_mod_cast dense
  have sumCast : (F.vertices : ℤ) + F.rows ≤ 2 * ((max F.vertices F.rows : ℕ) : ℤ) := by
    exact_mod_cast (show F.vertices + F.rows ≤ 2 * max F.vertices F.rows by omega)
  have nTrim : ((F.vertices - 2 : ℕ) : ℤ) ≤ (F.vertices : ℤ) := by exact_mod_cast Nat.sub_le F.vertices 2
  have pTrim : ((F.rows - 2 : ℕ) : ℤ) ≤ (F.rows : ℤ) := by exact_mod_cast Nat.sub_le F.rows 2
  have posScore : 0 < terminalCutScore (a : ℤ) (b : ℤ) F.vertices F.rows F.mass := by
    unfold terminalCutScore
    have enough : ¬ F.vertices + F.rows ≤ 2 := by
      intro small
      have oneN : F.vertices = 1 := by omega
      have oneP : F.rows = 1 := by omega
      have upper : F.mass ≤ 1 := cutMass_le_one F.paths simple (by simpa) (by simpa)
      omega
    simp only [enough, ↓reduceIte, paidCutScore]
    have aCost := mul_le_mul_of_nonneg_left nTrim (Int.natCast_nonneg a)
    have bCost := mul_le_mul_of_nonneg_left pTrim (Int.natCast_nonneg b)
    nlinarith only [aCost, bCost, aCast, bCast, maxCast, sumCast]
  obtain ⟨G, terminal, pair, nFit, pFit, upper, score, labelFloor, rowFloor⟩ :=
    exists_positive_score_pair_terminal F (Int.natCast_nonneg a) (Int.natCast_nonneg b) simple free connected posScore
  have labels (v : Fin G.vertices) : a + 3 ≤ (univ.filter fun i => v ∈ G.paths i).card := by
    exact_mod_cast labelFloor v
  have rows (i : Fin G.rows) : b + 3 ≤ (G.paths i).length := by exact_mod_cast rowFloor i
  have labelMass : (a + 3) * G.vertices ≤ G.mass := by
    calc
      _ = ∑ _ : Fin G.vertices, (a + 3) := by simp [Nat.mul_comm]
      _ ≤ ∑ v : Fin G.vertices, (occurrences (fun i => (G.paths i).toFinset) v).card :=
        sum_le_sum fun v _ => by simpa [occurrences] using labels v
      _ = G.mass := by
        rw [sum_occurrences]
        exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (terminal.2.2.1 i)
  have rowMass : (b + 3) * G.rows ≤ G.mass := by
    calc
      _ = ∑ _ : Fin G.rows, (b + 3) := by simp [Nat.mul_comm]
      _ ≤ ∑ i, (G.paths i).length := sum_le_sum fun i _ => rows i
      _ = G.mass := rfl
  have mean {q w : ℕ} (qPos : 0 < q)
      (enough : (2 * F.mass / (5 * q) + 3) * w ≤ G.mass) :
      2 * F.mass * w ≤ 5 * G.mass * q := by
    have whole : 2 * F.mass ≤ 5 * q * (2 * F.mass / (5 * q) + 3) := by
      have bound := (Nat.div_lt_iff_lt_mul (show 0 < 5 * q by omega)).mp
        (show 2 * F.mass / (5 * q) < 2 * F.mass / (5 * q) + 3 by omega)
      simpa [Nat.mul_comm] using bound.le
    calc
      _ ≤ (5 * q * (2 * F.mass / (5 * q) + 3)) * w := Nat.mul_le_mul_right _ whole
      _ = 5 * ((2 * F.mass / (5 * q) + 3) * w) * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ enough)
  have gPos := (positive_cut_score_dimensions (Int.natCast_nonneg a) (Int.natCast_nonneg b) score).2
  exact ⟨G, ⟨terminal, pair⟩, nFit, pFit, gPos, upper, mean nPos labelMass, mean pPos rowMass, labels, rows⟩

/-- A sufficiently dense connected input has a pair-terminal block fitting
both budgets and preserving each mean within a factor of nine. -/
theorem exists_compatible_pair_terminal_incidence_family (F : OrderedIncidenceFamily) {k : ℕ}
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (dense : 20 * max F.vertices F.rows < F.mass) :
    ∃ G : OrderedIncidenceFamily, G.IsPairTerminal k ∧
      G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧ 0 < G.mass ∧ G.mass ≤ F.mass ∧
      F.mass * G.vertices ≤ 9 * G.mass * F.vertices ∧
      F.mass * G.rows ≤ 9 * G.mass * F.rows := by
  obtain ⟨G, terminal, nFit, pFit, positive, massFit, nMean, pMean, _, _⟩ :=
    exists_compatible_pair_terminal_incidence_family_with_degree_floors F simple free connected dense
  refine ⟨G, terminal, nFit, pFit, positive, massFit, ?_, ?_⟩
  · simp only [Nat.mul_assoc] at nMean ⊢
    omega
  · simp only [Nat.mul_assoc] at pMean ⊢
    omega

/-- The output-average bound restricted to dense pair-terminal blocks. -/
def DensePairTerminalHalfSixOutputBound (K : ℕ) : Prop :=
  ∀ F : OrderedIncidenceFamily, F.IsPairTerminal 6 →
    10 * max F.vertices F.rows < F.mass →
    ∃ G : OrderedIncidenceFamily, G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧
      (∀ i, (G.paths i).Nodup) ∧ HalfBridgeFree (Before G.paths) 6 ∧
      F.mass ≤ K * G.mass ∧ G.mass ≤ F.mass ∧ listOutputAverageCaps G.paths

/-- The output-average bound on dense pair-terminal blocks with at least
41 incidences at each row and label. -/
def DensePairTerminalMinDegreeHalfSixOutputBound (K : ℕ) : Prop :=
  ∀ F : OrderedIncidenceFamily, F.IsPairTerminal 6 →
    10 * max F.vertices F.rows < F.mass →
    (∀ v : Fin F.vertices, 41 ≤ (univ.filter fun i => v ∈ F.paths i).card) →
    (∀ i : Fin F.rows, 41 ≤ (F.paths i).length) →
    ∃ G : OrderedIncidenceFamily, G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧
      (∀ i, (G.paths i).Nodup) ∧ HalfBridgeFree (Before G.paths) 6 ∧
      F.mass ≤ K * G.mass ∧ G.mass ≤ F.mass ∧ listOutputAverageCaps G.paths

/-- A cleaner for dense pair-terminal blocks with minimum degree 41
suffices for connected dense incidence cores, at most tripling the
mean comparison before the disjoint-copy rounding. -/
theorem connectedDenseIncidenceCoreHalfSixOutputBound_of_pair_terminal_min_degree {K : ℕ}
    (onPairTerminal : DensePairTerminalMinDegreeHalfSixOutputBound K) :
    ConnectedDenseIncidenceCoreHalfSixOutputBound (6 * K) := by
  intro n p hn hp paths simple free _ connected dense
  let F : OrderedIncidenceFamily := ⟨n,p,paths⟩
  change 97 * max F.vertices F.rows < F.mass at dense
  obtain ⟨G,terminal,nFit,pFit,gPos,gUpper,nMean,pMean,labelFloor,rowFloor⟩ :=
    exists_compatible_pair_terminal_incidence_family_with_degree_floors F simple free connected (by omega)
  have nMeanThree : F.mass * G.vertices ≤ 3 * G.mass * F.vertices := by
    simp only [Nat.mul_assoc] at nMean ⊢
    omega
  have pMeanThree : F.mass * G.rows ≤ 3 * G.mass * F.rows := by
    simp only [Nat.mul_assoc] at pMean ⊢
    omega
  have denseSide {w ambient : ℕ} (wPos : 0 < w)
      (aDense : 97 * ambient < F.mass) (mean : F.mass * w ≤ 3 * G.mass * ambient) :
      10 * w < G.mass := by
    have compare : (3 * (10 * w)) * ambient < (3 * G.mass) * ambient := calc
      _ = (30 * ambient) * w := by ring
      _ ≤ (97 * ambient) * w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ < F.mass * w := Nat.mul_lt_mul_of_pos_right aDense wPos
      _ ≤ _ := mean
    have scaled := Nat.lt_of_mul_lt_mul_right compare
    omega
  have gDense : 10 * max G.vertices G.rows < G.mass := by
    rw [mul_max]
    exact max_lt
      (denseSide (by have := terminal.dimensions.1; omega)
        ((Nat.mul_le_mul_left 97 (le_max_left _ _)).trans_lt dense) nMeanThree)
      (denseSide (by have := terminal.dimensions.2; omega)
        ((Nat.mul_le_mul_left 97 (le_max_right _ _)).trans_lt dense) pMeanThree)
  have floor {q : ℕ} (pos : 0 < q) (bound : q ≤ max F.vertices F.rows) :
      41 ≤ 2 * F.mass / (5 * q) + 3 := by
    have scale : 97 * q < F.mass := (Nat.mul_le_mul_left 97 bound).trans_lt dense
    have enough : 38 ≤ 2 * F.mass / (5 * q) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 5 * q)).mpr (by omega)
    omega
  have labels (v : Fin G.vertices) : 41 ≤ (univ.filter fun i => v ∈ G.paths i).card :=
    (floor hn (le_max_left _ _)).trans (labelFloor v)
  have rows (i : Fin G.rows) : 41 ≤ (G.paths i).length :=
    (floor hp (le_max_right _ _)).trans (rowFloor i)
  obtain ⟨H,vFit,qFit,cleanSimple,cleanFree,retained,hUpper,caps⟩ := onPairTerminal G terminal gDense labels rows
  have productPos : 0 < K * H.mass := gPos.trans_le retained
  obtain ⟨vPos,qPos⟩ := cutMass_dims (paths := H.paths) (Nat.pos_of_mul_pos_left productPos)
  simp only [Fintype.card_fin] at vPos qPos
  have lift {small clean ambient : ℕ} (fit : clean ≤ small)
      (mean : F.mass * small ≤ 3 * G.mass * ambient) :
      F.mass * clean ≤ (3 * K) * H.mass * ambient := calc
    _ ≤ F.mass * small := Nat.mul_le_mul_left _ fit
    _ ≤ _ := mean.trans <| by
      rw [Nat.mul_assoc 3 K H.mass]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ retained)
  obtain ⟨v,vFit',q,qFit',out,outSimple,outFree,lower,upper,outCaps,_⟩ :=
    exists_output_caps_from_compatible_path_block (half := true) (C := 3 * K)
      H.paths cleanSimple cleanFree caps vPos qPos (Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right productPos))
      (vFit.trans nFit) (qFit.trans pFit) (Nat.pos_of_mul_pos_left productPos) (hUpper.trans gUpper)
      (lift vFit nMeanThree) (lift qFit pMeanThree)
  exact ⟨v,vFit',q,qFit',out,outSimple,outFree,
    by
      change F.mass ≤ _
      simpa only [← Nat.mul_assoc] using lower,upper,outCaps⟩

/-- It suffices to clean dense pair-terminal blocks. The copy count pays
for the loss in both means and the final integer rounding. -/
theorem connectedDenseIncidenceCoreHalfSixOutputBound_of_pair_terminal {K : ℕ}
    (onPairTerminal : DensePairTerminalHalfSixOutputBound K) :
    ConnectedDenseIncidenceCoreHalfSixOutputBound (18 * K) := by
  have restricted : DensePairTerminalMinDegreeHalfSixOutputBound K := fun F terminal dense _ _ =>
    onPairTerminal F terminal dense
  intro n p hn hp paths simple free neighbors connected dense
  obtain ⟨v,vFit,q,qFit,out,outSimple,outFree,lower,upper,outCaps⟩ :=
    connectedDenseIncidenceCoreHalfSixOutputBound_of_pair_terminal_min_degree restricted
      n p hn hp paths simple free neighbors connected dense
  exact ⟨v,vFit,q,qFit,out,outSimple,outFree,
    lower.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (by decide))),upper,outCaps⟩


end OnlineReachabilityPreservers
