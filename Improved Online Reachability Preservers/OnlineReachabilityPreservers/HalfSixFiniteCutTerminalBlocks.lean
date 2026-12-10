import OnlineReachabilityPreservers.HalfSixFiniteEndpointCuts
import OnlineReachabilityPreservers.HalfSixPairTerminalBlocks

/-! Positive-score reduction through finite incidence separators. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- The endpoint budget saved by a split pays for small branches provided
one branch exceeds the cutoff. -/
private theorem sum_truncated_sizes_with_small_charge {I : Type*} (s : Finset I) (sizes : I → ℕ)
    (base : ℕ) (positive : ∀ i ∈ s, 0 < sizes i)
    {j : I} (hj : j ∈ s) (large : base < sizes j) :
    (∑ i ∈ s, ((sizes i - base) + if sizes i ≤ base then 1 else 0)) ≤ (∑ i ∈ s, sizes i) - base := by
  classical
  rw [← sum_erase_add s _ hj, ← sum_erase_add s sizes hj]
  simp only [show ¬ sizes j ≤ base from not_le_of_gt large, ↓reduceIte, add_zero]
  have other : (∑ i ∈ s.erase j, ((sizes i - base) + if sizes i ≤ base then 1 else 0)) ≤
      ∑ i ∈ s.erase j, sizes i := by
    apply sum_le_sum
    intro i on
    have pos := positive i (mem_of_mem_erase on)
    split <;> omega
  omega

private theorem quarter_square_partition (t : ℕ) :
    t * t / 4 = (t / 2) * (t - t / 2) := by
  let l := t / 2
  change t * t / 4 = l * (t - l)
  have parity : t = 2 * l ∨ t = 2 * l + 1 := by dsimp [l]; omega
  rcases parity with even | odd
  · have tl : t - l = l := by omega
    rw [tl]
    apply Nat.div_eq_of_lt_le <;> nlinarith only [even]
  · have tl : t - l = l + 1 := by omega
    rw [tl]
    apply Nat.div_eq_of_lt_le <;> nlinarith only [odd]

private theorem next_quarter_square_partition (t : ℕ) :
    (t + 1) * (t + 1) / 4 = (t / 2 + 1) * (t - t / 2) := by
  let l := t / 2
  change (t + 1) * (t + 1) / 4 = (l + 1) * (t - l)
  have parity : t = 2 * l ∨ t = 2 * l + 1 := by dsimp [l]; omega
  rcases parity with even | odd
  · have tl : t - l = l := by omega
    rw [tl]
    apply Nat.div_eq_of_lt_le <;> nlinarith only [even]
  · have tl : t - l = l + 1 := by omega
    rw [tl]
    apply Nat.div_eq_of_lt_le <;> nlinarith only [odd]

/-- The slightly larger parent square pays all tiny branches even with a
quadratic cost of just the next quarter-square. -/
theorem all_small_branch_mass_le_next_quarter_square {t N M : ℕ} (two : 2 ≤ t) (large : t < N)
    (parent : 4 * M ≤ N * N) (children : M ≤ N * (t * t / 4)) :
    M ≤ ((t + 1) * (t + 1) / 4) * (N - t) := by
  let r := N - t
  let l := t / 2
  let q := t - l
  let C := (t + 1) * (t + 1) / 4
  have nEq : N = t + r := by dsimp [r]; omega
  have one : 1 ≤ r := by dsimp [r]; omega
  have cap : t * t / 4 = l * q := quarter_square_partition t
  have cost : C = (l + 1) * q := next_quarter_square_partition t
  change M ≤ C * r
  by_cases far : t*l ≤ r
  · have expand : (t + r) * (l * q) = (t*l + r*l) * q := by ring
    calc
      _ ≤ N * (t * t / 4) := children
      _ = (t*l + r*l) * q := by rw [nEq, cap, expand]
      _ ≤ (r + r*l) * q := Nat.mul_le_mul_right _ (Nat.add_le_add_right far _)
      _ = _ := by rw [cost]; ring
  by_cases rOne : r = 1
  · rw [rOne, mul_one]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [nEq, rOne] at parent; simpa [Nat.mul_comm] using parent)
  · have rTwo : 2 ≤ r := by omega
    have twiceL : 2 * l ≤ t := by dsimp [l]; omega
    have scale : 2 * r < t * t := calc
      _ < 2 * (t*l) := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge far) (by decide)
      _ = t * (2*l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ twiceL
    have prod : (r:ℤ) ≤ ((r:ℤ) - 1) * ((t:ℤ)*t - r) := by
      have scale' : 2 * (r:ℤ) < (t:ℤ)*t := by exact_mod_cast scale
      have first : 1 ≤ (r:ℤ) - 1 := by omega
      have second : (r:ℤ) ≤ (t:ℤ)*t-r := by omega
      nlinarith only [mul_le_mul first second (by positivity : 0 ≤ (r:ℤ)) (by omega : 0 ≤ (r:ℤ)-1)]
    have square : N * N ≤ r * ((t+1)*(t+1)) - r := by
      have bound : (N:ℤ)*(N:ℤ) + r ≤ (r:ℤ)*(((t:ℤ)+1)*((t:ℤ)+1)) := by
        rw [nEq, Nat.cast_add]
        nlinarith only [prod]
      have asNat : N*N + r ≤ r*((t+1)*(t+1)) := by exact_mod_cast bound
      omega
    have round : ((t+1)*(t+1)) - 1 ≤ 4*C := by
      have parity : t = 2*l ∨ t = 2*l+1 := by dsimp [l]; omega
      rcases parity with even | odd
      · have eqQ : q = l := by dsimp [q]; omega
        rw [cost, eqQ]
        have identity : (t+1)*(t+1) = 4*((l+1)*l)+1 := by nlinarith only [even]
        omega
      · have eqQ : q = l+1 := by dsimp [q]; omega
        rw [cost, eqQ]
        have identity : (t+1)*(t+1) = 4*((l+1)*(l+1)) := by nlinarith only [odd]
        omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ ≤ N*N := parent
      _ ≤ r * ((t+1)*(t+1)) - r := square
      _ = r * (((t+1)*(t+1)) - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ ≤ r * (4*C) := Nat.mul_le_mul_left _ round
      _ = _ := by ring

/-- In a split restoring `d` endpoints, residual sizes are charged above `t-d`.
If no large branch pays the specified score, the split cannot cover a positive parent score. -/
theorem exists_positive_branch_after_bounded_incidence_cut_of_sharp_cost {I : Type*}
    (parts : Finset I) (sizes mass fees : I → ℕ) {d t N M F cost : ℕ}
    (two : 2 ≤ t) (cutSmall : d ≤ t) (parentLarge : t < N) (costLarge : (t + 1) * (t + 1) / 4 ≤ cost)
    (parentMassBound : 4 * M ≤ N * N)
    (residual : (∑ i ∈ parts, sizes i) ≤ N - d)
    (positive : ∀ i ∈ parts, 0 < sizes i)
    (covered : M ≤ ∑ i ∈ parts, mass i)
    (feesFit : (∑ i ∈ parts, fees i) ≤ F)
    (smallMass : ∀ i ∈ parts, sizes i ≤ t - d → mass i ≤ t * t / 4)
    (parentScore : cost * (N - t) + F < M) :
    ∃ i ∈ parts, t - d < sizes i ∧ cost * (sizes i - (t - d)) + fees i < mass i := by
  classical
  let base := t - d
  let cap := t * t / 4
  have smallCost : cap ≤ cost :=
    (Nat.div_le_div_right (c := 4) (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))).trans costLarge
  have baseFit : N - d - base = N - t := by dsimp [base]; omega
  by_contra! noBranch
  by_cases someLarge : ∃ j ∈ parts, base < sizes j
  · obtain ⟨j, hj, large⟩ := someLarge
    have ledger := sum_truncated_sizes_with_small_charge parts sizes base positive hj large
    have debit : (∑ i ∈ parts, ((sizes i - base) + if sizes i ≤ base then 1 else 0)) ≤ N - t := by
      simpa only [← baseFit] using ledger.trans (Nat.sub_le_sub_right residual base)
    have charge i (on : i ∈ parts) : mass i ≤
        cost * ((sizes i - base) + if sizes i ≤ base then 1 else 0) + fees i := by
      by_cases small : sizes i ≤ base
      · have bound := smallMass i on small
        simp only [small, ↓reduceIte, Nat.sub_eq_zero_of_le small, zero_add, mul_one]
        omega
      · simpa [small, base] using noBranch i on (Nat.lt_of_not_ge small)
    have total : (∑ i ∈ parts, mass i) ≤ cost * (N - t) + F := calc
      _ ≤ ∑ i ∈ parts, (cost * ((sizes i - base) + if sizes i ≤ base then 1 else 0) + fees i) :=
        sum_le_sum charge
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ debit) feesFit
    exact (not_lt_of_ge (covered.trans total)) parentScore
  · have allSmallMass : M ≤ parts.card * cap := calc
      _ ≤ ∑ i ∈ parts, mass i := covered
      _ ≤ ∑ _i ∈ parts, cap := sum_le_sum fun i on => smallMass i on (by
        exact Nat.le_of_not_gt (fun big => someLarge ⟨i,on,big⟩))
      _ = _ := by simp
    have cardLe : parts.card ≤ ∑ i ∈ parts, sizes i := by
      simpa using (sum_le_sum (fun i on => positive i on) : (∑ _i ∈ parts, 1) ≤ ∑ i ∈ parts, sizes i)
    have children : M ≤ N * cap :=
      allSmallMass.trans (Nat.mul_le_mul_right cap (cardLe.trans (residual.trans (Nat.sub_le _ _))))
    have total : M ≤ cost * (N - t) :=
      (all_small_branch_mass_le_next_quarter_square two parentLarge parentMassBound children).trans
        (Nat.mul_le_mul_right _ costLarge)
    exact (not_lt_of_ge (total.trans (Nat.le_add_right _ _))) parentScore

/-- Weighted support charges for a block after allowing `t` restored endpoints. -/
def finiteCutCost (t cost a b n p : ℕ) : ℕ :=
  cost * (n + p - t) + (a * (n - t) + b * (p - t))

private theorem simple_rows_mass_le {A I : Type*} [Fintype A] [Fintype I]
    (rows : I → List A) (simple : ∀ i, (rows i).Nodup) :
    (∑ i, (rows i).length) ≤ Fintype.card A * Fintype.card I := by
  classical
  have cap (i : I) : (rows i).length ≤ Fintype.card A := by
    rw [← List.toFinset_card_of_nodup (simple i)]
    exact card_le_univ _
  calc
    _ ≤ ∑ _i : I, Fintype.card A := sum_le_sum fun i _ => cap i
    _ = _ := by simp [mul_comm]

/-- A positive score on the parent is inherited by a branch of any proper
separator of size at most `t`. Branches with at most `t` endpoints are discarded. -/
theorem finiteIncidenceBranch_inherits_score_of_sharp_cost {n p t cost a b : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (cut : Finset (Fin p ⊕ Fin n))
    (proper : IsIncidenceSeparator (pathIncidenceGraph paths) cut) (small : cut.card ≤ t)
    (twoEndpoints : 2 ≤ t) (costLarge : (t + 1) * (t + 1) / 4 ≤ cost) (parentLarge : t < n + p)
    (parent : finiteCutCost t cost a b n p < ∑ i, (paths i).length) :
    ∃ c ∈ finiteCutResidualComponents (pathIncidenceGraph paths) cut,
      t < (finiteIncidenceBranchLabels paths cut c).card + (finiteIncidenceBranchRows paths cut c).card ∧
      finiteCutCost t cost a b (finiteIncidenceBranchLabels paths cut c).card
        (finiteIncidenceBranchRows paths cut c).card < ∑ i, (finiteIncidenceBranchPaths paths cut c i).length := by
  classical
  let G := pathIncidenceGraph paths
  let parts := finiteCutResidualComponents G cut
  let labels := fun c => (finiteIncidenceBranchLabels paths cut c).card
  let rows := fun c => (finiteIncidenceBranchRows paths cut c).card
  let total := fun c => (finiteCutBranchEndpoints G cut c).card
  let sizes := fun c => total c - cut.card
  let mass := fun c => ∑ i, (finiteIncidenceBranchPaths paths cut c i).length
  let fees := fun c => a * (labels c - t) + b * (rows c - t)
  have two := two_le_finiteCutResidualComponents_of_separator proper
  have nonempty : parts.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) two)
  have totalFit : (∑ c ∈ parts, sizes c) ≤ n + p - cut.card := by
    simpa only [parts, sizes, total, Fintype.card_sum, Fintype.card_fin, add_comm] using
      finiteCutBranch_total_debit G cut
  have degree := finiteIncidenceBranch_debits paths cut small
  have feesFit : ∑ c ∈ parts, fees c ≤ a * (n - t) + b * (p - t) := by
    simp only [fees, sum_add_distrib, ← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left a degree.1) (Nat.mul_le_mul_left b degree.2)
  have counts c : labels c + rows c = total c := finiteIncidenceBranch_card paths cut c
  have more c (hc : c ∈ parts) : cut.card < total c := finiteCutBranch_card_gt_cut hc
  have smallMass c (hc : c ∈ parts) (below : sizes c ≤ t - cut.card) : mass c ≤ t * t / 4 := by
    have bound : labels c + rows c ≤ t := by
      have := counts c
      have := more c hc
      dsimp only [sizes] at below
      omega
    have simple' (i : finiteIncidenceBranchRows paths cut c) :
        (finiteIncidenceBranchPaths paths cut c i).Nodup := restrictListPath_nodup (simple i.val) _
    have massCap : mass c ≤ labels c * rows c := by
      simpa only [Fintype.card_coe, labels, rows] using simple_rows_mass_le (finiteIncidenceBranchPaths paths cut c) simple'
    apply massCap.trans
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_
    rw [Nat.mul_comm _ 4]
    calc
      _ = 4 * labels c * rows c := by ring
      _ ≤ (labels c + rows c)^2 := four_mul_le_sq_add _ _
      _ ≤ t * t := by simpa only [pow_two] using Nat.mul_le_mul bound bound
  have parentMassBound : 4 * (∑ i, (paths i).length) ≤ (n + p) * (n + p) := by
    have massCap : (∑ i, (paths i).length) ≤ n * p := by
      simpa only [Fintype.card_fin] using simple_rows_mass_le paths simple
    calc
      _ ≤ 4 * (n * p) := Nat.mul_le_mul_left _ massCap
      _ ≤ _ := by simpa only [Nat.mul_assoc, pow_two] using four_mul_le_sq_add n p
  obtain ⟨c, hc, large, trial⟩ := exists_positive_branch_after_bounded_incidence_cut_of_sharp_cost parts sizes mass fees
    twoEndpoints small parentLarge costLarge parentMassBound totalFit (fun c hc => Nat.sub_pos_of_lt (more c hc))
    (finiteIncidenceBranch_mass_cover paths simple cut nonempty) feesFit smallMass parent
  have eq : sizes c - (t - cut.card) = labels c + rows c - t := by
    dsimp only [sizes]
    rw [counts]
    omega
  have sizeable : t < labels c + rows c := by
    have := counts c
    dsimp only [sizes] at large
    omega
  exact ⟨c, hc, sizeable, by rwa [eq] at trial⟩

private theorem deleteIncidencesAt_singleton {A : Type*} [DecidableEq A] (G : SimpleGraph A) (x : A) :
    deleteIncidencesAt G {x} = G.deleteIncidenceSet x := by
  ext a b
  simp [deleteIncidencesAt, SimpleGraph.deleteIncidenceSet_adj]

private theorem isIncidenceSeparator_of_distinct_components {A : Type*} {G : SimpleGraph A}
    {cut : Finset A} {c d : (deleteIncidencesAt G cut).ConnectedComponent} (different : c ≠ d)
    (outsideC : ∀ u ∈ cut, u ∉ c.supp) (outsideD : ∀ u ∈ cut, u ∉ d.supp) : IsIncidenceSeparator G cut := by
  classical
  obtain ⟨x, hx⟩ := c.nonempty_supp
  obtain ⟨y, hy⟩ := d.nonempty_supp
  exact ⟨x, y, fun hit => outsideC x hit hx, fun hit => outsideD y hit hy,
    fun route => different (((c.mem_supp_iff x).mp hx).symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr route).trans ((d.mem_supp_iff y).mp hy)))⟩

private theorem no_proper_single_cut {n p t : ℕ} {paths : Fin p → List (Fin n)} (positive : 0 < t)
    (noSmall : ∀ cut : Finset (Fin p ⊕ Fin n), cut.card ≤ t → ¬ IsIncidenceSeparator (pathIncidenceGraph paths) cut) :
    ¬ HasProperIncidenceCut paths := by
  classical
  have prove (w : Fin p ⊕ Fin n) :
      ¬ ∃ c d : (pathIncidenceGraph (omitIncidenceEndpoint paths w)).ConnectedComponent,
        c ≠ d ∧ w ∉ c.supp ∧ w ∉ d.supp := by
    have eq : deleteIncidencesAt (pathIncidenceGraph paths) {w} =
        pathIncidenceGraph (omitIncidenceEndpoint paths w) := by
      rw [deleteIncidencesAt_singleton, pathIncidenceGraph_omitEndpoint]
    rw [← eq]
    rintro ⟨c, d, different, hc, hd⟩
    exact noSmall {w} (by simpa using Nat.succ_le_of_lt positive) (isIncidenceSeparator_of_distinct_components different
      (by simpa using hc) (by simpa using hd))
  rintro (⟨r, bad⟩ | ⟨v, bad⟩)
  · exact prove (.inl r) bad
  · exact prove (.inr v) bad

private theorem unreachable_after_removing_neighbors {A : Type*} {G : SimpleGraph A} {cut : Finset A} {x y : A}
    (different : x ≠ y) (cover : ∀ z, G.Adj x z → z ∈ cut) :
    ¬ (deleteIncidencesAt G cut).Reachable x y := by
  rintro ⟨walk⟩
  cases walk with
  | nil => exact different rfl
  | cons step _ => exact step.2.2 (cover _ step.1)

private theorem finiteCutFree_large_dimensions {n p t : ℕ} {paths : Fin p → List (Fin n)}
    (twoN : 2 ≤ n) (twoP : 2 ≤ p)
    (noSmall : ∀ cut : Finset (Fin p ⊕ Fin n), cut.card ≤ t → ¬ IsIncidenceSeparator (pathIncidenceGraph paths) cut) :
    t < n ∧ t < p := by
  classical
  constructor
  · by_contra! small
    let cut := (univ : Finset (Fin n)).map (Function.Embedding.inr : Fin n ↪ (Fin p ⊕ Fin n))
    let i : Fin p := ⟨0, by omega⟩
    let j : Fin p := ⟨1, by omega⟩
    have diff : (Sum.inl i : Fin p ⊕ Fin n) ≠ .inl j := by
      intro same
      have := congrArg Fin.val (Sum.inl.inj same)
      simp [i, j] at this
    exact noSmall cut (by simpa [cut]) ⟨.inl i, .inl j, by simp [cut], by simp [cut],
      unreachable_after_removing_neighbors diff (by
        rintro (x | x) on
        · exact False.elim on
        · simp [cut])⟩
  · by_contra! small
    let cut := (univ : Finset (Fin p)).map (Function.Embedding.inl : Fin p ↪ (Fin p ⊕ Fin n))
    let v : Fin n := ⟨0, by omega⟩
    let w : Fin n := ⟨1, by omega⟩
    have diff : (Sum.inr v : Fin p ⊕ Fin n) ≠ .inr w := by
      intro same
      have := congrArg Fin.val (Sum.inr.inj same)
      simp [v, w] at this
    exact noSmall cut (by simpa [cut]) ⟨.inr v, .inr w, by simp [cut], by simp [cut],
      unreachable_after_removing_neighbors diff (by
        rintro (x | x) on
        · simp [cut]
        · exact False.elim on)⟩

local notation "Before" => SourceAudit.BeforeIn

/-- A connected simple ordered family with no separator of at most `t` endpoints. -/
def OrderedIncidenceFamily.IsFiniteCutTerminal (F : OrderedIncidenceFamily) (k t : ℕ) : Prop :=
  F.IsTerminal k ∧ ∀ cut : Finset (Fin F.rows ⊕ Fin F.vertices), cut.card ≤ t →
    ¬ IsIncidenceSeparator (pathIncidenceGraph F.paths) cut

private theorem restricted_branch_mass_le {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (A : Finset (Fin n)) (B : Finset (Fin p)) :
    (∑ i, (restrictListPaths paths A B i).length) ≤ ∑ i, (paths i).length := by
  classical
  rw [incidence_mass_restrict_rectangle paths simple A B, ← pieceIncidences_card simple univ]
  exact card_filter_le _ _

private theorem finiteCutCost_erase_label {t cost a b n p : ℕ} (enough : t < n) :
    finiteCutCost t cost a b (n - 1) p + (a + cost) = finiteCutCost t cost a b n p := by
  have total : n + p - t = n - 1 + p - t + 1 := by omega
  have side : n - t = n - 1 - t + 1 := by omega
  unfold finiteCutCost
  rw [total, side]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

private theorem finiteCutCost_erase_row {t cost a b n p : ℕ} (enough : t < p) :
    finiteCutCost t cost a b n (p - 1) + (b + cost) = finiteCutCost t cost a b n p := by
  have swap (n p : ℕ) : finiteCutCost t cost a b n p = finiteCutCost t cost b a p n := by
    unfold finiteCutCost
    rw [Nat.add_comm n p, add_comm (a * (n - t))]
  rw [swap, swap n p]
  exact finiteCutCost_erase_label enough

/-- Positive-score restriction and separation down to an ordered block with
no small separator. Within the block the score also pays the degree floors. -/
theorem exists_scored_finite_cut_terminal_of_sharp_cost (F : OrderedIncidenceFamily)
    {k t cost a b : ℕ} (two : 2 ≤ t) (costLarge : (t + 1) * (t + 1) / 4 ≤ cost)
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (large : t < F.vertices + F.rows) (positive : finiteCutCost t cost a b F.vertices F.rows < F.mass) :
    ∃ J : OrderedIncidenceFamily, J.IsFiniteCutTerminal k t ∧
      J.vertices ≤ F.vertices ∧ J.rows ≤ F.rows ∧ J.mass ≤ F.mass ∧
      finiteCutCost t cost a b J.vertices J.rows < J.mass ∧
      (∀ v : Fin J.vertices, a + cost + (J.mass - finiteCutCost t cost a b J.vertices J.rows) ≤
        (univ.filter fun i => v ∈ J.paths i).card) ∧
      (∀ i : Fin J.rows, b + cost + (J.mass - finiteCutCost t cost a b J.vertices J.rows) ≤ (J.paths i).length) := by
  classical
  let Result (G : OrderedIncidenceFamily) :=
    ∃ J : OrderedIncidenceFamily, J.IsFiniteCutTerminal k t ∧
      J.vertices ≤ G.vertices ∧ J.rows ≤ G.rows ∧ J.mass ≤ G.mass ∧
      finiteCutCost t cost a b J.vertices J.rows < J.mass ∧
      (∀ v : Fin J.vertices, a + cost + (J.mass - finiteCutCost t cost a b J.vertices J.rows) ≤
        (univ.filter fun i => v ∈ J.paths i).card) ∧
      (∀ i : Fin J.rows, b + cost + (J.mass - finiteCutCost t cost a b J.vertices J.rows) ≤ (J.paths i).length)
  change Result F
  induction F using (measure fun G : OrderedIncidenceFamily => G.vertices + G.rows).wf.induction with
  | h F ih =>
    have descend (A : Finset (Fin F.vertices)) (B : Finset (Fin F.rows))
        (branchConnected : (pathIncidenceGraph (restrictListPaths F.paths A B)).Connected)
        (less : A.card + B.card < F.vertices + F.rows)
        (more : t < A.card + B.card)
        (pos : finiteCutCost t cost a b A.card B.card < ∑ i, (restrictListPaths F.paths A B i).length) : Result F := by
      let rows := restrictListPaths F.paths A B
      let G := relabelIncidenceFamily rows
      have nBound : A.card ≤ F.vertices := by simpa using card_le_univ A
      have pBound : B.card ≤ F.rows := by simpa using card_le_univ B
      have massBound : (∑ i, (rows i).length) ≤ F.mass := restricted_branch_mass_le F.paths simple A B
      obtain ⟨mass, simple', free'⟩ := relabelIncidenceFamily_spec rows
        (fun i => restrictListPath_nodup (simple i.val) A) (restrictListPaths_halfFree simple free A B)
      have dimsN : G.vertices = A.card := Fintype.card_coe _
      have dimsP : G.rows = B.card := Fintype.card_coe _
      have less' : G.vertices + G.rows < F.vertices + F.rows := by rwa [dimsN, dimsP]
      have more' : t < G.vertices + G.rows := by rwa [dimsN, dimsP]
      have pos' : finiteCutCost t cost a b G.vertices G.rows < G.mass := by rwa [dimsN, dimsP, mass]
      obtain ⟨J, term, vn, rn, mn, score, labelFloor, rowFloor⟩ := ih G less' simple' free'
        (pathIncidenceGraph_relabelListPathsFin_connected branchConnected) more' pos'
      exact ⟨J, term, vn.trans (dimsN ▸ nBound), rn.trans (dimsP ▸ pBound),
        mn.trans (mass ▸ massBound), score, labelFloor, rowFloor⟩
    by_cases separator : ∃ cut : Finset (Fin F.rows ⊕ Fin F.vertices), cut.card ≤ t ∧
        IsIncidenceSeparator (pathIncidenceGraph F.paths) cut
    · obtain ⟨cut, fits, proper, minimum⟩ := exists_minimum_incidenceSeparator separator
      obtain ⟨c, hc, large', score⟩ := finiteIncidenceBranch_inherits_score_of_sharp_cost F.paths simple cut proper fits two costLarge large positive
      let A := finiteIncidenceBranchLabels F.paths cut c
      let B := finiteIncidenceBranchRows F.paths cut c
      obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp (two_le_finiteCutResidualComponents_of_separator proper)
      have bound : (finiteCutBranchEndpoints (pathIncidenceGraph F.paths) cut c).card <
          F.vertices + F.rows := by
        have strict : (finiteCutBranchEndpoints (pathIncidenceGraph F.paths) cut c).card <
            Fintype.card (Fin F.rows ⊕ Fin F.vertices) := by
          by_cases eq : x = c
          · exact finiteCutBranch_endpoint_count_lt hy (fun same => diff (eq.trans same.symm))
          · exact finiteCutBranch_endpoint_count_lt hx eq
        simpa only [Fintype.card_sum, Fintype.card_fin, add_comm] using strict
      have dec : A.card + B.card < F.vertices + F.rows :=
        (finiteIncidenceBranch_card F.paths cut c).trans_lt bound
      exact descend A B (finiteIncidenceBranch_connected F.paths cut minimum hc) dec large' score
    push Not at separator
    have single : ¬ HasProperIncidenceCut F.paths := no_proper_single_cut (by omega) separator
    have total : F.mass ≤ F.vertices * F.rows := by
      simpa only [Fintype.card_fin, OrderedIncidenceFamily.mass] using simple_rows_mass_le F.paths simple
    have productPos : 0 < F.vertices * F.rows := (lt_of_le_of_lt (Nat.zero_le _) positive).trans_le total
    have nPos := Nat.pos_of_mul_pos_right productPos
    have pPos := Nat.pos_of_mul_pos_left productPos
    have dimensions := incidenceCutFree_dimensions F.paths nPos pPos single
    obtain small | ⟨twoN, twoP⟩ := dimensions
    · omega
    obtain ⟨wideN, wideP⟩ := finiteCutFree_large_dimensions twoN twoP separator
    let surplus := F.mass - finiteCutCost t cost a b F.vertices F.rows
    by_cases labelFloor : ∀ v : Fin F.vertices, a + cost + surplus ≤ (univ.filter fun i => v ∈ F.paths i).card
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
      apply descend A B (incidence_connected_after_removing_label pPos single v)
      · omega
      · omega
      · rw [nDrop, pKeep]
        have pay := finiteCutCost_erase_label (cost := cost) (a := a) (b := b) (p := F.rows) wideN
        dsimp only [surplus] at low
        omega
    by_cases rowFloor : ∀ i : Fin F.rows, b + cost + surplus ≤ (F.paths i).length
    · exact ⟨F, ⟨⟨twoN, twoP, simple, free, connected, single⟩, separator⟩, le_rfl, le_rfl, le_rfl,
        positive, labelFloor, rowFloor⟩
    · push Not at rowFloor
      obtain ⟨r, low⟩ := rowFloor
      let A : Finset (Fin F.vertices) := univ
      let B := univ.erase r
      have nKeep : A.card = F.vertices := by simp [A]
      have pDrop : B.card = F.rows - 1 := by simp [B, card_erase_of_mem]
      have loss := incidence_mass_after_removing_row F.paths simple r
      change (∑ i, (restrictListPaths F.paths A B i).length) + (F.paths r).length = F.mass at loss
      apply descend A B (incidence_connected_after_removing_row nPos single r)
      · omega
      · omega
      · rw [nKeep, pDrop]
        have pay := finiteCutCost_erase_row (cost := cost) (a := a) (b := b) (n := F.vertices) wideP
        dsimp only [surplus] at low
        omega

/-- A no-small-cut terminal has more than `t` endpoints on each side. -/
theorem OrderedIncidenceFamily.IsFiniteCutTerminal.dimensions {F : OrderedIncidenceFamily} {k t : ℕ}
    (terminal : F.IsFiniteCutTerminal k t) : t < F.vertices ∧ t < F.rows :=
  finiteCutFree_large_dimensions terminal.1.1 terminal.1.2.1 terminal.2

/-- Above the stated density threshold there is a connected ordered block
with no separator of size at most `t`, the same half-bridge cutoff, both
compatible means, and the joint lower bound at its own averages. -/
theorem exists_compatible_finite_cut_terminal_incidence_family_of_sharp_cost (F : OrderedIncidenceFamily)
    {k t cost : ℕ} (two : 2 ≤ t) (costLarge : (t + 1) * (t + 1) / 4 ≤ cost)
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (dense : 10 * cost * max F.vertices F.rows < F.mass) :
    ∃ G : OrderedIncidenceFamily, G.IsFiniteCutTerminal k t ∧
      G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧ 0 < G.mass ∧ G.mass ≤ F.mass ∧
      2 * F.mass * G.vertices ≤ 5 * G.mass * F.vertices ∧
      2 * F.mass * G.rows ≤ 5 * G.mass * F.rows ∧
      (∀ v : Fin G.vertices, 2 * F.mass / (5 * F.vertices) + cost + 1 ≤ (univ.filter fun i => v ∈ G.paths i).card) ∧
      (∀ i : Fin G.rows, 2 * F.mass / (5 * F.rows) + cost + 1 ≤ (G.paths i).length) ∧
      G.CombinedDegreeLowerBound := by
  classical
  have massPos : 0 < F.mass := by omega
  have product : F.mass ≤ F.vertices * F.rows := by
    simpa only [Fintype.card_fin, OrderedIncidenceFamily.mass] using simple_rows_mass_le F.paths simple
  have nPos := Nat.pos_of_mul_pos_right (massPos.trans_le product)
  have pPos := Nat.pos_of_mul_pos_left (massPos.trans_le product)
  have leCost : t ≤ cost := by
    have square : 4 * t ≤ (t + 1) * (t + 1) := by
      simpa only [Nat.mul_one, pow_two] using four_mul_le_sq_add t (1 : ℕ)
    exact ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by simpa only [Nat.mul_comm] using square)).trans costLarge
  have large : t < F.vertices + F.rows := by
    by_contra! tiny
    have contradict : F.mass ≤ 10 * cost * max F.vertices F.rows := calc
      _ ≤ F.vertices * F.rows := product
      _ ≤ (10 * cost) * max F.vertices F.rows := Nat.mul_le_mul (by omega) (le_max_right _ _)
    omega
  let a := 2 * F.mass / (5 * F.vertices)
  let b := 2 * F.mass / (5 * F.rows)
  have feeN : 5 * (a * (F.vertices - t)) ≤ 2 * F.mass := calc
    _ ≤ 5 * (a * F.vertices) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (5 * F.vertices) * a := by ring
    _ ≤ _ := Nat.mul_div_le _ _
  have feeP : 5 * (b * (F.rows - t)) ≤ 2 * F.mass := calc
    _ ≤ 5 * (b * F.rows) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (5 * F.rows) * b := by ring
    _ ≤ _ := Nat.mul_div_le _ _
  have geometry : 5 * (cost * (F.vertices + F.rows - t)) ≤ 10 * cost * max F.vertices F.rows := calc
    _ ≤ 5 * (cost * (2 * max F.vertices F.rows)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have positive : finiteCutCost t cost a b F.vertices F.rows < F.mass := by
    have sumFee : 5 * finiteCutCost t cost a b F.vertices F.rows < 5 * F.mass := by
      unfold finiteCutCost
      rw [Nat.mul_add, Nat.mul_add]
      omega
    exact Nat.lt_of_mul_lt_mul_left sumFee
  obtain ⟨G, term, nFit, pFit, upper, score, labelFloor, rowFloor⟩ :=
    exists_scored_finite_cut_terminal_of_sharp_cost F two costLarge simple free connected large positive
  let s := G.mass - finiteCutCost t cost a b G.vertices G.rows
  have sPos : 0 < s := Nat.sub_pos_of_lt score
  have labels v : a + cost + 1 ≤ (univ.filter fun i => v ∈ G.paths i).card := by
    have := labelFloor v
    omega
  have rows i : b + cost + 1 ≤ (G.paths i).length := by
    have := rowFloor i
    omega
  have labelMass : (a + cost + 1) * G.vertices ≤ G.mass := by
    calc
      _ = ∑ _ : Fin G.vertices, (a + cost + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v : Fin G.vertices, (occurrences (fun i => (G.paths i).toFinset) v).card :=
        sum_le_sum fun v _ => by simpa [occurrences] using labels v
      _ = G.mass := by
        rw [sum_occurrences]
        exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (term.1.2.2.1 i)
  have rowMass : (b + cost + 1) * G.rows ≤ G.mass := by
    calc
      _ = ∑ _ : Fin G.rows, (b + cost + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ i, (G.paths i).length := sum_le_sum fun i _ => rows i
      _ = G.mass := rfl
  have mean {q w : ℕ} (qPos : 0 < q)
      (enough : (2 * F.mass / (5 * q) + cost + 1) * w ≤ G.mass) :
      2 * F.mass * w ≤ 5 * G.mass * q := by
    have whole : 2 * F.mass ≤ 5 * q * (2 * F.mass / (5 * q) + cost + 1) := by
      have bound := (Nat.div_lt_iff_lt_mul (show 0 < 5 * q by omega)).mp
        (show 2 * F.mass / (5 * q) < 2 * F.mass / (5 * q) + cost + 1 by omega)
      simpa [Nat.mul_comm] using bound.le
    calc
      _ ≤ (5 * q * (2 * F.mass / (5 * q) + cost + 1)) * w := Nat.mul_le_mul_right _ whole
      _ = 5 * ((2 * F.mass / (5 * q) + cost + 1) * w) * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ enough)
  have combined : G.CombinedDegreeLowerBound := by
    intro v i
    have height : G.mass ≤ (a + cost) * G.vertices + (b + cost) * G.rows + s := by
      have expand : G.mass = finiteCutCost t cost a b G.vertices G.rows + s := by
        dsimp only [s]
        omega
      rw [expand]
      apply Nat.add_le_add_right
      unfold finiteCutCost
      calc
        _ ≤ cost * (G.vertices + G.rows) + (a * G.vertices + b * G.rows) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
            (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
        _ = _ := by ring
    have credit : s ≤ G.vertices * s := Nat.le_mul_of_pos_left _ (by have := term.1.1; omega)
    have power : G.mass ≤ G.vertices * (a + cost + s) + G.rows * (b + cost + s) := by
      calc
        _ ≤ (a + cost) * G.vertices + (b + cost) * G.rows + s := height
        _ ≤ (a + cost) * G.vertices + (b + cost) * G.rows + (G.vertices * s + G.rows * s) :=
          Nat.add_le_add_left (credit.trans (Nat.le_add_right _ _)) _
        _ = _ := by ring
    exact power.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (labelFloor v)) (Nat.mul_le_mul_left _ (rowFloor i)))
  exact ⟨G, term, nFit, pFit, (Nat.zero_le _).trans_lt score, upper, mean nPos labelMass, mean pPos rowMass,
    labels, rows, combined⟩

private theorem sharper_cost_le_twice_quarter_square {t : ℕ} (two : 2 ≤ t) :
    (t + 1) * (t + 1) / 4 ≤ 2 * (t * t / 4) := by
  rw [next_quarter_square_partition, quarter_square_partition t]
  have one : 1 ≤ t / 2 := by omega
  calc
    _ ≤ (2 * (t / 2)) * (t - t / 2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem exists_positive_branch_after_bounded_incidence_cut {I : Type*}
    (parts : Finset I) (sizes mass fees : I → ℕ) {d t N M F cost : ℕ}
    (two : 2 ≤ t) (cutSmall : d ≤ t) (parentLarge : t < N) (costLarge : 2 * (t * t / 4) ≤ cost)
    (parentMassBound : 4 * M ≤ N * N)
    (residual : (∑ i ∈ parts, sizes i) ≤ N - d)
    (positive : ∀ i ∈ parts, 0 < sizes i)
    (covered : M ≤ ∑ i ∈ parts, mass i)
    (feesFit : (∑ i ∈ parts, fees i) ≤ F)
    (smallMass : ∀ i ∈ parts, sizes i ≤ t - d → mass i ≤ t * t / 4)
    (parentScore : cost * (N - t) + F < M) :
    ∃ i ∈ parts, t - d < sizes i ∧ cost * (sizes i - (t - d)) + fees i < mass i :=
  exists_positive_branch_after_bounded_incidence_cut_of_sharp_cost parts sizes mass fees two cutSmall parentLarge (sharper_cost_le_twice_quarter_square two |>.trans costLarge)
    parentMassBound residual positive covered feesFit smallMass parentScore

theorem finiteIncidenceBranch_inherits_score {n p t cost a b : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (cut : Finset (Fin p ⊕ Fin n))
    (proper : IsIncidenceSeparator (pathIncidenceGraph paths) cut) (small : cut.card ≤ t)
    (twoEndpoints : 2 ≤ t) (costLarge : 2 * (t * t / 4) ≤ cost) (parentLarge : t < n + p)
    (parent : finiteCutCost t cost a b n p < ∑ i, (paths i).length) :
    ∃ c ∈ finiteCutResidualComponents (pathIncidenceGraph paths) cut,
      t < (finiteIncidenceBranchLabels paths cut c).card + (finiteIncidenceBranchRows paths cut c).card ∧
      finiteCutCost t cost a b (finiteIncidenceBranchLabels paths cut c).card
        (finiteIncidenceBranchRows paths cut c).card < ∑ i, (finiteIncidenceBranchPaths paths cut c i).length :=
  finiteIncidenceBranch_inherits_score_of_sharp_cost paths simple cut proper small twoEndpoints (sharper_cost_le_twice_quarter_square twoEndpoints |>.trans costLarge)
    parentLarge parent

theorem exists_scored_finite_cut_terminal (F : OrderedIncidenceFamily)
    {k t cost a b : ℕ} (two : 2 ≤ t) (costLarge : 2 * (t * t / 4) ≤ cost)
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (large : t < F.vertices + F.rows) (positive : finiteCutCost t cost a b F.vertices F.rows < F.mass) :
    ∃ J : OrderedIncidenceFamily, J.IsFiniteCutTerminal k t ∧
      J.vertices ≤ F.vertices ∧ J.rows ≤ F.rows ∧ J.mass ≤ F.mass ∧
      finiteCutCost t cost a b J.vertices J.rows < J.mass ∧
      (∀ v : Fin J.vertices, a + cost + (J.mass - finiteCutCost t cost a b J.vertices J.rows) ≤
        (univ.filter fun i => v ∈ J.paths i).card) ∧
      (∀ i : Fin J.rows, b + cost + (J.mass - finiteCutCost t cost a b J.vertices J.rows) ≤ (J.paths i).length) :=
  exists_scored_finite_cut_terminal_of_sharp_cost F two (sharper_cost_le_twice_quarter_square two |>.trans costLarge) simple free connected large positive

theorem exists_compatible_finite_cut_terminal_incidence_family (F : OrderedIncidenceFamily)
    {k t cost : ℕ} (two : 2 ≤ t) (costLarge : 2 * (t * t / 4) ≤ cost)
    (simple : ∀ i, (F.paths i).Nodup) (free : HalfBridgeFree (Before F.paths) k)
    (connected : (pathIncidenceGraph F.paths).Connected)
    (dense : 10 * cost * max F.vertices F.rows < F.mass) :
    ∃ G : OrderedIncidenceFamily, G.IsFiniteCutTerminal k t ∧
      G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧ 0 < G.mass ∧ G.mass ≤ F.mass ∧
      2 * F.mass * G.vertices ≤ 5 * G.mass * F.vertices ∧
      2 * F.mass * G.rows ≤ 5 * G.mass * F.rows ∧
      (∀ v : Fin G.vertices, 2 * F.mass / (5 * F.vertices) + cost + 1 ≤ (univ.filter fun i => v ∈ G.paths i).card) ∧
      (∀ i : Fin G.rows, 2 * F.mass / (5 * F.rows) + cost + 1 ≤ (G.paths i).length) ∧
      G.CombinedDegreeLowerBound :=
  exists_compatible_finite_cut_terminal_incidence_family_of_sharp_cost F two (sharper_cost_le_twice_quarter_square two |>.trans costLarge) simple free connected dense

/-- The half-six cleaning problem with a fixed separator limit and fixed minimum degree. -/
def FiniteCutTerminalHalfSixOutputBound (t minimum K : ℕ) : Prop :=
  ∀ F : OrderedIncidenceFamily, F.IsFiniteCutTerminal 6 t →
    (∀ v : Fin F.vertices, minimum ≤ (univ.filter fun i => v ∈ F.paths i).card) →
    (∀ i : Fin F.rows, minimum ≤ (F.paths i).length) → F.CombinedDegreeLowerBound →
    ∃ G : OrderedIncidenceFamily, G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧
      (∀ i, (G.paths i).Nodup) ∧ HalfBridgeFree (Before G.paths) 6 ∧
      F.mass ≤ K * G.mass ∧ G.mass ≤ F.mass ∧ listOutputAverageCaps G.paths

private theorem clean_connected_finite_cut_core {n p K t cost : ℕ}
    (two : 2 ≤ t) (costLarge : (t + 1) * (t + 1) / 4 ≤ cost)
    (paths : Fin p → List (Fin n)) (hn : 0 < n) (hp : 0 < p) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (connected : (pathIncidenceGraph paths).Connected)
    (dense : 97 * max n p < ∑ i, (paths i).length)
    (enough : 10 * cost * max n p < ∑ i, (paths i).length)
    (onTerminal : FiniteCutTerminalHalfSixOutputBound t (cost + 39) K) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      (∑ i, (paths i).length) ≤ (5 * K) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (paths i).length) ∧ listOutputAverageCaps clean := by
  let F : OrderedIncidenceFamily := ⟨n, p, paths⟩
  change 97 * max F.vertices F.rows < F.mass at dense
  obtain ⟨G, terminal, nFit, pFit, gPos, gUpper, nMean, pMean, labelFloor, rowFloor, combined⟩ :=
    exists_compatible_finite_cut_terminal_incidence_family_of_sharp_cost F two costLarge simple free connected enough
  have floor {q : ℕ} (pos : 0 < q) (bound : q ≤ max F.vertices F.rows) :
      cost + 39 ≤ 2 * F.mass / (5 * q) + cost + 1 := by
    have scale : 97 * q < F.mass := (Nat.mul_le_mul_left 97 bound).trans_lt dense
    have enough : 38 ≤ 2 * F.mass / (5 * q) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 5 * q)).mpr (by omega)
    omega
  have labels (v : Fin G.vertices) : cost + 39 ≤ (univ.filter fun i => v ∈ G.paths i).card :=
    (floor hn (le_max_left _ _)).trans (labelFloor v)
  have rows (i : Fin G.rows) : cost + 39 ≤ (G.paths i).length :=
    (floor hp (le_max_right _ _)).trans (rowFloor i)
  obtain ⟨H,vFit,qFit,cleanSimple,cleanFree,retained,hUpper,caps⟩ := onTerminal G terminal labels rows combined
  have productPos : 0 < K * H.mass := gPos.trans_le retained
  have cleanPos : 0 < H.mass := Nat.pos_of_mul_pos_left productPos
  have dimensions : H.mass ≤ H.vertices * H.rows := by
    simpa only [Fintype.card_fin, OrderedIncidenceFamily.mass] using simple_rows_mass_le H.paths cleanSimple
  have nClean := Nat.pos_of_mul_pos_right (cleanPos.trans_le dimensions)
  have pClean := Nat.pos_of_mul_pos_left (cleanPos.trans_le dimensions)
  have lift {small clean ambient : ℕ} (fit : clean ≤ small)
      (mean : 2 * F.mass * small ≤ 5 * G.mass * ambient) :
      2 * F.mass * clean ≤ (5 * K) * H.mass * ambient := calc
    _ ≤ 2 * F.mass * small := Nat.mul_le_mul_left _ fit
    _ ≤ _ := mean.trans <| by
      rw [Nat.mul_assoc 5 K H.mass]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ retained)
  obtain ⟨v,vFit',q,qFit',out,outSimple,outFree,lower,upper,outCaps⟩ :=
    exists_output_caps_from_doubled_path_block (half := true) H.paths cleanSimple cleanFree caps nClean pClean
    (vFit.trans nFit) (qFit.trans pFit) cleanPos (hUpper.trans gUpper)
    (by have := Nat.pos_of_mul_pos_right productPos; omega : 2 ≤ 5 * K)
    (lift vFit nMean) (lift qFit pMean)
  exact ⟨v,vFit',q,qFit',out,outSimple,outFree,lower,upper,outCaps⟩

/-- A fixed cut size is enough for a uniform reduction. The lower-density
branch uses a single path or singleton rows, within the original budgets. -/
theorem connectedDenseIncidenceCoreHalfSixOutputBound_of_finite_cut_terminal {K t cost : ℕ}
    (two : 2 ≤ t) (costLarge : (t + 1) * (t + 1) / 4 ≤ cost)
    (onTerminal : FiniteCutTerminalHalfSixOutputBound t (cost + 39) K) :
    ConnectedDenseIncidenceCoreHalfSixOutputBound (max (10 * cost) (5 * K)) := by
  intro n p hn hp paths simple free _ connected dense
  let F : OrderedIncidenceFamily := ⟨n, p, paths⟩
  change 97 * max F.vertices F.rows < F.mass at dense
  by_cases low : F.mass ≤ 10 * cost * max F.vertices F.rows
  · have nLarge : n ≤ F.mass := by
      have := le_max_left F.vertices F.rows
      change F.vertices ≤ F.mass
      omega
    have pLarge : p ≤ F.mass := by
      have := le_max_right F.vertices F.rows
      change F.rows ≤ F.mass
      omega
    obtain ⟨v,vFit,q,qFit,out,outSimple,outFree,lower,upper,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp nLarge pLarge low
    exact ⟨v,vFit,q,qFit,out,outSimple,outFree,
      lower.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),upper,caps⟩
  obtain ⟨v,vFit,q,qFit,out,outSimple,outFree,lower,upper,outCaps⟩ :=
    clean_connected_finite_cut_core two costLarge paths hn hp simple free connected dense (Nat.lt_of_not_ge low) onTerminal
  exact ⟨v,vFit,q,qFit,out,outSimple,outFree,
    lower.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),upper,outCaps⟩

/-- The half-six cleaning problem restricted to blocks with no separator
of at most four endpoints, both degree floors 47, and the joint bound. -/
def FourCutTerminalHalfSixOutputBound (K : ℕ) : Prop :=
  ∀ F : OrderedIncidenceFamily, F.IsFiniteCutTerminal 6 4 →
    (∀ v : Fin F.vertices, 47 ≤ (univ.filter fun i => v ∈ F.paths i).card) →
    (∀ i : Fin F.rows, 47 ≤ (F.paths i).length) → F.CombinedDegreeLowerBound →
    ∃ G : OrderedIncidenceFamily, G.vertices ≤ F.vertices ∧ G.rows ≤ F.rows ∧
      (∀ i, (G.paths i).Nodup) ∧ HalfBridgeFree (Before G.paths) 6 ∧
      F.mass ≤ K * G.mass ∧ G.mass ≤ F.mass ∧ listOutputAverageCaps G.paths

/-- At the original connected-core density threshold, it suffices to
clean terminal blocks with no separator of at most four endpoints. -/
theorem connectedDenseIncidenceCoreHalfSixOutputBound_of_four_cut_terminal {K : ℕ}
    (onTerminal : FourCutTerminalHalfSixOutputBound K) : ConnectedDenseIncidenceCoreHalfSixOutputBound (5 * K) := by
  intro n p hn hp paths simple free _ connected dense
  exact clean_connected_finite_cut_core (t := 4) (cost := 8) (by decide) (by decide)
    paths hn hp simple free connected dense (by omega) onTerminal

/-- A five-endpoint separator reduction at the existing density threshold. -/
theorem connectedDenseIncidenceCoreHalfSixOutputBound_of_five_cut_terminal {K : ℕ}
    (onTerminal : FiniteCutTerminalHalfSixOutputBound 5 48 K) : ConnectedDenseIncidenceCoreHalfSixOutputBound (5 * K) := by
  intro n p hn hp paths simple free _ connected dense
  exact clean_connected_finite_cut_core (t := 5) (cost := 9) (by decide) (by decide)
    paths hn hp simple free connected dense (by omega) onTerminal

/-- The restricted four-cut cleaner suffices for all indexed simple
half-six-free families at their output averages. -/
theorem regularization_list_output_average_half_six_of_four_cut_terminal {n p K : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (onTerminal : FourCutTerminalHalfSixOutputBound K) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ max 392 ((196 * (40 * K) + 194) / 195) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have core : DenseIncidenceCoreHalfSixOutputBound n p (40 * K) := by
    simpa only [← Nat.mul_assoc] using denseIncidenceCoreHalfSixOutputBound_of_connected
      (connectedDenseIncidenceCoreHalfSixOutputBound_of_four_cut_terminal onTerminal)
  exact regularization_list_output_average_half_six_reduce_to_incidence_core paths simple free hn hp dense long core

/-- The restricted four-cut cleaner also suffices in the distinct
nonempty path convention. -/
theorem regularization_literal_output_average_half_six_of_four_cut_terminal {n p K : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (onTerminal : FourCutTerminalHalfSixOutputBound K) :
    let M := ∑ i, (paths i).length
    let factor := max 392 ((196 * (40 * K) + 194) / 195)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (18 * factor) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have core : DenseIncidenceCoreHalfSixOutputBound n p (40 * K) := by
    simpa only [← Nat.mul_assoc] using denseIncidenceCoreHalfSixOutputBound_of_connected
      (connectedDenseIncidenceCoreHalfSixOutputBound_of_four_cut_terminal onTerminal)
  exact regularization_literal_output_average_half_six_reduce_to_incidence_core paths distinct valid free hn hp dense core

end OnlineReachabilityPreservers
