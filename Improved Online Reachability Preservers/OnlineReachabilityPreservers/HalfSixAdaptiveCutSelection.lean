import OnlineReachabilityPreservers.HalfSixAdaptiveVertexBlocks

/-! Select a sparse family of safe consecutive degree boundaries. -/

namespace OnlineReachabilityPreservers

open Finset

/-- A smallest subset meeting every required interval has a private
interval for each cut. The private intervals at alternate cuts are
separated by at least `D + 1` in their start positions. -/
theorem exists_sparse_degree_cuts {d D : ℕ} (allowed : Finset ℕ) (required : ℕ → Prop)
    (covers : ∀ r, r + D < d → required r → ¬Disjoint allowed (Ioc r (r + D))) :
    ∃ cuts ⊆ allowed, (∀ r, r + D < d → required r → ¬Disjoint cuts (Ioc r (r + D))) ∧
      (cuts.card + 1) / 2 * (D + 1) ≤ d ∧
      ∃ start : Fin cuts.card → ℕ, Function.Injective start ∧
        ∀ i, start i + D < d ∧ required (start i) := by
  classical
  let valid (s : Finset ℕ) := ∀ r, r + D < d → required r → ¬Disjoint s (Ioc r (r + D))
  let candidates := allowed.powerset.filter valid
  have validOf (s : Finset ℕ) : s ∈ candidates ↔ s ⊆ allowed ∧ valid s := by
    simp [candidates, valid]
  obtain ⟨cuts, selected, minimal⟩ := exists_min_image candidates Finset.card
    ⟨allowed, (validOf _).mpr ⟨Subset.rfl, covers⟩⟩
  have inside : cuts ⊆ allowed := ((validOf _).mp selected).1
  have hits : valid cuts := ((validOf _).mp selected).2
  refine ⟨cuts, inside, hits, ?_⟩
  have privateWindow (t : ℕ) (on : t ∈ cuts) :
      ∃ r, r + D < d ∧ required r ∧ t ∈ Ioc r (r + D) ∧ Disjoint (cuts.erase t) (Ioc r (r + D)) := by
    have fails : ¬valid (cuts.erase t) := by
      intro would
      have here := (validOf _).mpr ⟨(erase_subset _ _).trans inside, would⟩
      exact (not_le_of_gt (card_erase_lt_of_mem on)) (minimal _ here)
    unfold valid at fails
    push Not at fails
    obtain ⟨r, fit, need, disjoint⟩ := fails
    obtain ⟨w, inCuts, inWindow⟩ := not_disjoint_iff.mp (hits r fit need)
    have eq : w = t := by
      by_contra different
      exact Finset.disjoint_left.mp disjoint (mem_erase.mpr ⟨different, inCuts⟩) inWindow
    exact ⟨r, fit, need, eq ▸ inWindow, disjoint⟩
  let label (i : Fin cuts.card) := ((cuts.orderIsoOfFin rfl) i).val
  have on (i : Fin cuts.card) : label i ∈ cuts := ((cuts.orderIsoOfFin rfl) i).property
  have ordered : StrictMono label := (cuts.orderIsoOfFin rfl).strictMono
  choose start fit needed contains exclusive using fun i => privateWindow (label i) (on i)
  refine ⟨?_, ?_⟩
  · have gap (i j k : Fin cuts.card) (ij : i < j) (jk : j < k) :
        start i + D < start k := by
      have inc := ordered ij
      have inc' := ordered jk
      have beyond : start i + D < label j := by
        by_contra! le
        exact Finset.disjoint_left.mp (exclusive i) (mem_erase.mpr ⟨inc.ne', on j⟩)
          (mem_Ioc.mpr ⟨(mem_Ioc.mp (contains i)).1.trans inc, le⟩)
      have before : label j ≤ start k := by
        by_contra! le
        exact Finset.disjoint_left.mp (exclusive k) (mem_erase.mpr ⟨inc'.ne, on j⟩)
          (mem_Ioc.mpr ⟨le, inc'.le.trans (mem_Ioc.mp (contains k)).2⟩)
      exact beyond.trans_le before
    have lower (m : ℕ) (h : 2*m < cuts.card) : m * (D + 1) ≤ start ⟨2*m,h⟩ := by
      induction m with
      | zero => simp
      | succ m ih =>
        let i : Fin cuts.card := ⟨2*m, by omega⟩
        let j : Fin cuts.card := ⟨2*m+1, by omega⟩
        let k : Fin cuts.card := ⟨2*(m+1), h⟩
        have ij : i < j := by change 2*m < 2*m+1; omega
        have jk : j < k := by change 2*m+1 < 2*(m+1); omega
        have smaller := ih i.isLt
        change m*(D+1) ≤ start i at smaller
        have spacing := gap i j k ij jk
        change (m+1)*(D+1) ≤ start k
        rw [Nat.succ_mul]
        omega
    let m := (cuts.card+1)/2
    by_cases empty : m = 0
    · simpa only [m, empty, Nat.zero_mul] using Nat.zero_le d
    have position : 2*(m-1) < cuts.card := by dsimp [m] at *; omega
    have lo := lower (m-1) position
    have hi := fit ⟨2*(m-1), position⟩
    change m*(D+1) ≤ d
    have split : m = (m-1)+1 := by omega
    conv_lhs => rw [split, Nat.add_mul, Nat.one_mul]
    omega
  · refine ⟨start, ?_, fun i => ⟨fit i, needed i⟩⟩
    intro i j same
    by_contra different
    have labelNe := ordered.injective.ne different
    exact Finset.disjoint_left.mp (exclusive i) (mem_erase.mpr ⟨labelNe.symm, on j⟩)
      (same.symm ▸ contains j)

section

variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]

/-- Starts of degree windows that still need a cut. -/
def uncoveredDegreeWindows (seed : Finset ℕ) (d D : ℕ) : Finset ℕ :=
  (range (d - D)).filter fun r => Disjoint seed (Ioc r (r + D))

/-- Charge extra cuts by either the spacing bound or the number of
degree windows still uncovered. -/
def supplementalDegreeCutBudget (seed : Finset ℕ) (d D : ℕ) : ℕ :=
  min (2 * (d / (D + 1))) (uncoveredDegreeWindows seed d D).card

/-- Every backward terminal pattern has a join broken by a seed or a
middle interval avoided by all allowed positions. -/
def HalfSixTerminalSeedBoundariesSafe (paths : I → List V) (seed allowed : V → Finset ℕ) : Prop :=
  ∀ v (p : HalfSixTerminalPattern paths v), p.cycle 2 < p.cycle 0 →
    let r := listVertexArrivalRank paths p.triangle.river v
    let a := listVertexArrivalRank paths (p.triangle.arc 1) v
    let incoming := listVertexArrivalRank paths (p.cycle 2) v
    let outgoing := listVertexArrivalRank paths (p.cycle 0) v
    ¬Disjoint (seed v) (Ioc incoming r) ∨
      ¬Disjoint (seed v) (Ioc (min a outgoing) (max a outgoing)) ∨
      Disjoint (allowed v) (Ioc r a)

/-- Select a small family of boundaries while retaining the cuts that
already break terminal joins. Every other terminal interval must avoid
all allowed positions. -/
theorem exists_safe_degree_cuts {paths : I → List V} (D : ℕ) (seed allowed : V → Finset ℕ)
    (seedAllowed : ∀ v, seed v ⊆ allowed v)
    (covers : ∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
      ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe paths seed allowed) :
    ∃ cuts : V → Finset ℕ, (∀ v, seed v ⊆ cuts v ∧ cuts v ⊆ allowed v) ∧
      (∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (cuts v) (Ioc r (r + D))) ∧ HalfSixTerminalBoundariesSafe paths cuts ∧
      ∀ v, (cuts v).card ≤ (seed v).card +
        supplementalDegreeCutBudget (seed v) (occurrences (fun i => (paths i).toFinset) v).card D := by
  classical
  let degree (v : V) := (occurrences (fun i => (paths i).toFinset) v).card
  have atVertex (v : V) :
      ∃ extra ⊆ allowed v,
        (∀ r, r + D < degree v → Disjoint (seed v) (Ioc r (r + D)) →
          ¬Disjoint extra (Ioc r (r + D))) ∧
        extra.card ≤ supplementalDegreeCutBudget (seed v) (degree v) D := by
    obtain ⟨extra, included, hits, count, start, inj, starts⟩ := exists_sparse_degree_cuts (allowed v)
      (fun r => Disjoint (seed v) (Ioc r (r + D)))
      (fun r fit _ => covers v r fit)
    have divided := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mpr count
    refine ⟨extra, included, hits, ?_⟩
    unfold supplementalDegreeCutBudget
    apply le_min
    · change (extra.card+1)/2 ≤ degree v / (D+1) at divided
      omega
    · have countWindows : (univ : Finset (Fin extra.card)).card ≤
          (uncoveredDegreeWindows (seed v) (degree v) D).card := by
        apply card_le_card_of_injOn start _ inj.injOn
        intro i _
        have on := starts i
        change start i + D < degree v ∧ _ at on
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), on.2⟩
      simpa using countWindows
  choose extra included hits cost using atVertex
  let cuts (v : V) := seed v ∪ extra v
  have seedSub (v : V) : seed v ⊆ cuts v := subset_union_left
  have allowedSub (v : V) : cuts v ⊆ allowed v := union_subset (seedAllowed v) (included v)
  refine ⟨cuts, fun v => ⟨seedSub v, allowedSub v⟩, ?_, ?_,
    fun v => (card_union_le _ _).trans (Nat.add_le_add_left (cost v) _)⟩
  · intro v r fit noCut
    have before := noCut.mono_left (seedSub v)
    exact hits v r fit before (noCut.mono_left (show extra v ⊆ cuts v from subset_union_right))
  · intro v p back
    rcases safe v p back with early | late | kept
    · exact Or.inl fun noCut => early (noCut.mono_left (seedSub v))
    · exact Or.inr (Or.inl fun noCut => late (noCut.mono_left (seedSub v)))
    · exact Or.inr (Or.inr (kept.mono_left (allowedSub v)))

/-- The copy charge can be checked before the supplemental cuts are chosen. -/
theorem exists_safe_degree_cuts_within_budget {paths : I → List V} (D n : ℕ) (seed allowed : V → Finset ℕ)
    (seedAllowed : ∀ v, seed v ⊆ allowed v)
    (covers : ∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
      ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe paths seed allowed)
    (budget : let used := univ.biUnion fun i => (paths i).toFinset
      used.card + ∑ v ∈ used, ((seed v).card +
        supplementalDegreeCutBudget (seed v) (occurrences (fun i => (paths i).toFinset) v).card D) ≤ n) :
    ∃ cuts : V → Finset ℕ,
      (∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (cuts v) (Ioc r (r + D))) ∧ HalfSixTerminalBoundariesSafe paths cuts ∧
      (let used := univ.biUnion (fun i => (paths i).toFinset);
        used.card + (∑ v ∈ used, (cuts v).card) ≤ n) := by
  obtain ⟨cuts, _, spacing, guard, count⟩ :=
    exists_safe_degree_cuts D seed allowed seedAllowed covers safe
  refine ⟨cuts, spacing, guard, ?_⟩
  exact (Nat.add_le_add_left (sum_le_sum fun v _ => count v) _).trans budget

end

local notation "Before" => SourceAudit.BeforeIn

/-- Complete the supplied terminal-join cuts and regularize at the
original averages, accounting for supplemental boundaries in advance. -/
theorem regularization_list_frozen_half_six_of_allowed_degree_cuts {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length) (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (seed allowed : Fin n → Finset ℕ)
    (seedAllowed : ∀ v, seed v ⊆ allowed v)
    (covers : let D := 4*(∑ j, (paths j).length)/n
      ∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe paths seed allowed)
    (budget : let D := 4*(∑ j, (paths j).length)/n
      let used := univ.biUnion fun i => (paths i).toFinset
      used.card + ∑ v ∈ used, ((seed v).card +
        supplementalDegreeCutBudget (seed v) (occurrences (fun i => (paths i).toFinset) v).card D) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨cuts, spacing, guard, support⟩ := exists_safe_degree_cuts_within_budget
    (4*(∑ j, (paths j).length)/n) n seed allowed seedAllowed covers safe budget
  exact regularization_list_frozen_half_six_of_terminal_boundaries paths simple free (fun {_ _ _ _} => unique)
    hn hp dense long lengthCap cuts spacing support guard

/-- Complete the supplied terminal-join cuts and regularize at the
original averages, accounting for supplemental boundaries in advance. -/
theorem regularization_literal_frozen_half_six_of_allowed_degree_cuts {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (seed allowed : Fin n → Finset ℕ)
    (seedAllowed : ∀ v, seed v ⊆ allowed v)
    (covers : let D := 4*(∑ j, (paths j).length)/n
      ∀ v r, r + D < (occurrences (fun i => (paths i).toFinset) v).card →
        ¬Disjoint (allowed v) (Ioc r (r + D)))
    (safe : HalfSixTerminalSeedBoundariesSafe paths seed allowed)
    (budget : let D := 4*(∑ j, (paths j).length)/n
      let used := univ.biUnion fun i => (paths i).toFinset
      used.card + ∑ v ∈ used, ((seed v).card +
        supplementalDegreeCutBudget (seed v) (occurrences (fun i => (paths i).toFinset) v).card D) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨cuts, spacing, guard, support⟩ := exists_safe_degree_cuts_within_budget
    (4*(∑ j, (paths j).length)/n) n seed allowed seedAllowed covers safe budget
  exact regularization_literal_frozen_half_six_of_terminal_boundaries paths distinct valid free (fun {_ _ _ _} => unique)
    hn hp dense lengthCap cuts spacing support guard


namespace SourceAudit

private def doubleTerminalSource (i : Fin 12) : Fin 9 := (doubleTerminalRows i)[0]!
private def doubleTerminalTarget (i : Fin 12) : Fin 9 := (doubleTerminalRows i)[1]!

private instance (i : Fin 12) (x y : Fin 9) : Decidable (Before doubleTerminalRows i x y) := by
  unfold BeforeIn
  infer_instance

private theorem doubleTerminalStep (i : Fin 12) (x y : Fin 9) :
    Before doubleTerminalRows i x y ↔ x = doubleTerminalSource i ∧ y = doubleTerminalTarget i := by
  revert i x y
  decide +kernel

private theorem doubleTerminalTriangle (r a b : Fin 12)
    (first : doubleTerminalSource r = doubleTerminalSource a)
    (middle : doubleTerminalTarget a = doubleTerminalSource b)
    (last : doubleTerminalTarget r = doubleTerminalTarget b) :
    r = 1 ∨ r = 3 := by
  revert r a b
  decide +kernel

private theorem doubleTerminalCycle (out mid into : Fin 12)
    (first : doubleTerminalSource out = 0)
    (second : doubleTerminalTarget out = doubleTerminalSource mid)
    (third : doubleTerminalTarget mid = doubleTerminalSource into)
    (last : doubleTerminalTarget into = 0) :
    into = 0 ∨ into = 2 := by
  revert out mid into
  decide +kernel

/-- Cuts that break all earlier terminal joins in the twelve-row example. -/
def doubleTerminalSeed (v : Fin 9) : Finset ℕ := if v = 0 then {1, 3} else ∅

private theorem doubleTerminalSeed_safe (allowed : Fin 9 → Finset ℕ) :
    HalfSixTerminalSeedBoundariesSafe doubleTerminalRows doubleTerminalSeed allowed := by
  intro v p _
  obtain ⟨r₀,r₂⟩ := (doubleTerminalStep ..).mp p.triangle.riverStep
  obtain ⟨a₀,a₁⟩ := (doubleTerminalStep ..).mp (p.triangle.arcStep 0)
  obtain ⟨b₁,b₂⟩ := (doubleTerminalStep ..).mp (p.triangle.arcStep 1)
  have river := doubleTerminalTriangle _ _ _ (r₀.symm.trans a₀) (a₁.symm.trans b₁) (r₂.symm.trans b₂)
  have target : v = doubleTerminalTarget p.triangle.river := p.terminal.symm.trans r₂
  have root : v = 0 := by
    rcases river with h | h <;> rw [target, h] <;> decide +kernel
  obtain ⟨x₀,x₁⟩ := (doubleTerminalStep ..).mp p.outStep
  obtain ⟨y₁,y₂⟩ := (doubleTerminalStep ..).mp p.middleStep
  obtain ⟨z₂,z₀⟩ := (doubleTerminalStep ..).mp p.inStep
  have into := doubleTerminalCycle _ _ _ (x₀.symm.trans root)
    (x₁.symm.trans y₁) (y₂.symm.trans z₂) (z₀.symm.trans root)
  have earlier := p.earlier
  left
  subst v
  rcases river with h | h <;> rcases into with j | j
  all_goals try rw [h,j] at earlier
  all_goals try exact False.elim ((by decide : ¬ (2 : Fin 12) < 1) earlier)
  all_goals (rw [h,j]; decide +kernel)

private def doubleTerminalAllowed (v : Fin 9) : Finset ℕ :=
  if v = 0 then Ico 1 8 else ∅

private theorem doubleTerminalAllowed_covers (v : Fin 9) (r : ℕ)
    (fit : r + 4 < (occurrences (fun i => (doubleTerminalRows i).toFinset) v).card) :
    ¬ Disjoint (doubleTerminalAllowed v) (Ioc r (r + 4)) := by
  have degree : ∀ w : Fin 9,
      (occurrences (fun i => (doubleTerminalRows i).toFinset) w).card = if w = 0 then 8 else 2 := by
    decide +kernel
  by_cases terminal : v = 0
  · rw [degree] at fit
    have range : r + 4 < 8 := by simpa only [ite_eq_left terminal] using fit
    apply not_disjoint_iff.mpr
    refine ⟨r+1, ?_, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    rw [doubleTerminalAllowed, ite_eq_left terminal]
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [degree, ite_eq_right terminal] at fit
    omega

/-- Before any supplemental cuts, the two seeds leave a copy of degree five. -/
theorem doubleTerminalRows_seed_degree :
    (occurrences (fun i => (cutListVertexPaths doubleTerminalRows doubleTerminalSeed i).toFinset)
      ((0 : Fin 9), 2)).card = 5 := by
  decide +kernel

/-- The seeds cover every degree window except the one starting at rank three. -/
theorem doubleTerminalRows_seed_one_window :
    uncoveredDegreeWindows (doubleTerminalSeed 0) 8 4 = {3} := by
  decide +kernel

/-- The two seeds at the shared terminal alone leave an oversized block.
The supplemental selection meets width four with at most twelve labels. -/
theorem doubleTerminalRows_seeded_completion :
    ∃ cuts : Fin 9 → Finset ℕ, (∀ v, doubleTerminalSeed v ⊆ cuts v) ∧
      (∀ w, (occurrences (fun i => (cutListVertexPaths doubleTerminalRows cuts i).toFinset) w).card ≤ 4) ∧
      HalfBridgeFree (Before (cutListVertexPaths doubleTerminalRows cuts)) 6 ∧
      (∑ i, (cutListVertexPaths doubleTerminalRows cuts i).length) = 24 ∧
      (univ.biUnion fun i => (cutListVertexPaths doubleTerminalRows cuts i).toFinset).card ≤ 12 := by
  have allowed : ∀ v, doubleTerminalSeed v ⊆ doubleTerminalAllowed v := by decide +kernel
  obtain ⟨cuts, keeps, spacing, guard, charge⟩ :=
    exists_safe_degree_cuts 4 doubleTerminalSeed doubleTerminalAllowed allowed
      doubleTerminalAllowed_covers (doubleTerminalSeed_safe _)
  have simple : ∀ i, (doubleTerminalRows i).Nodup := by decide +kernel
  refine ⟨cuts, fun v => (keeps v).1, cutListVertexPaths_degree_le _ _ _ spacing,
    cutListVertexPaths_halfFree_six_of_terminal_boundaries simple (doubleTerminalRows_halfFree 6)
      (fun {_ _ _ _} => doubleTerminalRows_unique) _ guard, ?_, ?_⟩
  · simpa only [cutListVertexPaths, rankedListVertexPaths, List.length_map] using
      (by decide +kernel : (∑ i, (doubleTerminalRows i).length) = 24)
  let used : Finset (Fin 9) := univ.biUnion fun i => (doubleTerminalRows i).toFinset
  have enough : used.card + ∑ v ∈ used, ((doubleTerminalSeed v).card +
      supplementalDegreeCutBudget (doubleTerminalSeed v) (occurrences (fun i => (doubleTerminalRows i).toFinset) v).card 4) ≤ 12 := by
    decide +kernel
  exact (cutListVertexPaths_support_le _ _).trans
    ((Nat.add_le_add_left (sum_le_sum fun v _ => charge v) _).trans enough)

end SourceAudit

end OnlineReachabilityPreservers
