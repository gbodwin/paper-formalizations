import OnlineReachabilityPreservers.CyclicIntersections
import OnlineReachabilityPreservers.MarkedCycleTransversal

/-! Select one long row per support, and bound the short incidence
cycles when different supports meet in at most one label. -/

namespace OnlineReachabilityPreservers

open Finset

/-- At most two rows with a common pair of labels can have no parallel
ordered comparison between them. -/
theorem rows_with_same_large_support_card_le_two {p : ℕ} {V : Type*} [DecidableEq V]
    (paths : Fin p → List V) {k : ℕ} (free : HalfBridgeFree (SourceAudit.BeforeIn paths) k)
    (two : 2 ≤ k) (S : Finset V) (large : 2 ≤ S.card) :
    (univ.filter (fun i : Fin p => (paths i).toFinset = S)).card ≤ 2 := by
  classical
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  let orient (i : Fin p) : Bool := decide (SourceAudit.BeforeIn paths i x y)
  have inj : Set.InjOn orient ↑(univ.filter (fun i : Fin p => (paths i).toFinset = S)) := by
    intro a ha b hb eq
    have first := (mem_filter.mp ha).2
    have second := (mem_filter.mp hb).2
    by_contra different
    have before (i : Fin p) (support : (paths i).toFinset = S) :
        SourceAudit.BeforeIn paths i x y ∨ SourceAudit.BeforeIn paths i y x :=
      listBefore_total (List.mem_toFinset.mp (support.symm ▸ hx))
        (List.mem_toFinset.mp (support.symm ▸ hy)) ne
    rcases before a first with left | left
    · have right : SourceAudit.BeforeIn paths b x y := by
        have yes : orient a = true := decide_eq_true left
        have also : orient b = true := eq.symm.trans yes
        exact of_decide_eq_true also
      exact no_parallel_list_steps free two different left right
    · have right : SourceAudit.BeforeIn paths b y x := by
        rcases before b second with right | right
        · have yes : orient b = true := decide_eq_true right
          have also : SourceAudit.BeforeIn paths a x y := of_decide_eq_true (eq.trans yes : orient a = true)
          exact (Nat.lt_asymm also.2.2 left.2.2).elim
        · exact right
      exact no_parallel_list_steps free two different left right
  have bound :=
    card_le_card_of_injOn orient (fun _ _ => mem_univ _) inj
  simpa only [card_univ, Fintype.card_bool] using bound

/-- Keep one row for each support of size at least two. Keep singleton
and empty rows as well. This retains at least half of all incidences. -/
theorem exists_one_long_row_per_support {p k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (paths : Fin p → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (SourceAudit.BeforeIn paths) k)
    (two : 2 ≤ k) :
    ∃ kept : Fin p → List V,
      (∀ i, kept i = paths i ∨ kept i = []) ∧
      (∀ i, (paths i).length ≤ 1 → kept i = paths i) ∧
      (∀ i, ∃ j, (kept j).toFinset = (paths i).toFinset) ∧
      (∀ i j, 2 ≤ (kept i).length → (kept i).toFinset = (kept j).toFinset → i = j) ∧
      (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length) := by
  classical
  let q (i : Fin p) := (paths i).toFinset
  let fiber (S : Finset V) := univ.filter (fun i : Fin p => q i = S)
  let pick (S : Finset V) : Option (Fin p) :=
    if h : (fiber S).Nonempty then some h.choose else none
  let kept (i : Fin p) := if (q i).card ≤ 1 ∨ pick (q i) = some i then paths i else []
  have oldLength (i : Fin p) : (paths i).length = (q i).card :=
    (List.toFinset_card_of_nodup (simple i)).symm
  have sameOrEmpty i : kept i = paths i ∨ kept i = [] := by
    by_cases condition : (q i).card ≤ 1 ∨ pick (q i) = some i
    · exact Or.inl (ite_eq_left condition)
    · exact Or.inr (ite_eq_right condition)
  have keptLarge (i : Fin p) (long : 2 ≤ (kept i).length) :
      kept i = paths i ∧ pick (q i) = some i := by
    by_cases cond : (q i).card ≤ 1 ∨ pick (q i) = some i
    · have same : kept i = paths i := ite_eq_left cond
      exact ⟨same, cond.resolve_left (by rw [same, oldLength] at long; omega)⟩
    · exact (show ¬ 2 ≤ (kept i).length by simp [kept, cond]) long |>.elim
  refine ⟨kept, sameOrEmpty, ?_, ?_, ?_, ?_⟩
  · intro i short
    exact ite_eq_left (Or.inl ((oldLength i).symm ▸ short))
  · intro i
    have h : (fiber (q i)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have selected : h.choose ∈ fiber (q i) := h.choose_spec
    have qEq := (mem_filter.mp selected).2
    have picked : pick (q i) = some h.choose := dite_eq_left h
    have one : kept h.choose = paths h.choose := ite_eq_left (Or.inr (qEq.symm ▸ picked))
    exact ⟨h.choose, by rw [one]; exact qEq⟩
  · intro i j long equal
    obtain ⟨keepsI, pickI⟩ := keptLarge i long
    rcases sameOrEmpty j with keepsJ | nilJ
    · have common : q i = q j := by simpa only [keepsI, keepsJ] using equal
      have longJ : 2 ≤ (kept j).length := by rw [keepsJ, oldLength, ← common, ← oldLength, ← keepsI]; exact long
      exact Option.some.inj (pickI.symm.trans (common.symm ▸ (keptLarge j longJ).2))
    · have zero : (q i).card = 0 := by simp [q, ← keepsI, equal, nilJ]
      rw [keepsI, oldLength, zero] at long
      omega
  have budget (S : Finset V) :
      (∑ i ∈ fiber S, (paths i).length) ≤ 2*(∑ i ∈ fiber S, (kept i).length) := by
    by_cases tiny : S.card ≤ 1
    · have massEq : (∑ i ∈ fiber S, (kept i).length) = ∑ i ∈ fiber S, (paths i).length := by
        apply sum_congr rfl
        intro i on
        have support := (mem_filter.mp on).2
        have short : (q i).card ≤ 1 := support.symm ▸ tiny
        simp [kept, short]
      rw [massEq]
      omega
    · by_cases hab : (fiber S).Nonempty
      · have selected : hab.choose ∈ fiber S := hab.choose_spec
        have picked : pick S = some hab.choose := dite_eq_left hab
        have cover : q hab.choose = S := (mem_filter.mp selected).2
        have one : kept hab.choose = paths hab.choose := ite_eq_left (Or.inr (cover.symm ▸ picked))
        have keptMass : (kept hab.choose).length = S.card := by
          rw [one, oldLength, cover]
        have value : S.card ≤ ∑ i ∈ fiber S, (kept i).length := by
          rw [← keptMass]
          exact single_le_sum (fun i _ => Nat.zero_le ((kept i).length)) selected
        have before : (∑ i ∈ fiber S, (paths i).length) = (fiber S).card*S.card := by
          rw [← smul_eq_mul, ← sum_const]
          apply sum_congr rfl
          intro i on
          rw [oldLength, (mem_filter.mp on).2]
        have count := rows_with_same_large_support_card_le_two paths free two S (by omega)
        rw [before]
        exact (Nat.mul_le_mul_right _ count).trans (Nat.mul_le_mul_left _ value)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hab]
  rw [← sum_fiberwise (s := (univ : Finset (Fin p))) q (fun i => (paths i).length),
      ← sum_fiberwise (s := (univ : Finset (Fin p))) q (fun i => (kept i).length), Finset.mul_sum]
  exact sum_le_sum fun S _ => budget S

/-- If unequal supports meet in at most one label, keeping one long row
per support yields unique intersections while retaining at least half
the input mass. -/
theorem exists_unique_intersection_rows_of_equal_or_small_overlap {p k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (paths : Fin p → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (SourceAudit.BeforeIn paths) k)
    (two : 2 ≤ k)
    (overlap : ∀ i j, (paths i).toFinset ≠ (paths j).toFinset →
      ((paths i).toFinset ∩ (paths j).toFinset).card ≤ 1) :
    ∃ kept : Fin p → List V,
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ i, ∃ j, (kept j).toFinset = (paths i).toFinset) ∧
      (∀ i j, i ≠ j → ((kept i).toFinset ∩ (kept j).toFinset).card ≤ 1) ∧
      (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length) := by
  obtain ⟨kept, whole, _, represented, distinct, mass⟩ := exists_one_long_row_per_support paths simple free two
  have sub i : (kept i).Sublist (paths i) := by
    rcases whole i with copy | blank
    · rw [copy]
    · rw [blank]
      exact List.nil_sublist _
  refine ⟨kept, sub, represented, ?_, mass⟩
  intro i j ne
  by_cases equal : (kept i).toFinset = (kept j).toFinset
  · rw [← equal, inter_self]
    exact (List.toFinset_card_le _).trans (by
      have short : ¬ 2 ≤ (kept i).length := fun h => ne (distinct i j h equal)
      omega)
  · rcases whole i with copyI | blankI
    · rcases whole j with copyJ | blankJ
      · rw [copyI, copyJ] at equal ⊢
        exact overlap i j equal
      · simp [blankJ]
    · simp [blankI]


/-- With unique row intersections the incidence graph has no square. -/
theorem pathIncidenceGraph_no_square_of_unique_rows {I V : Type*}
    (paths : I → List V)
    (unique : ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    {a : I ⊕ V} (w : (pathIncidenceGraph paths).Walk a a) (cycle : w.IsCycle) :
    w.length ≠ 4 := by
  intro length
  have opposite : w.getVert 0 ≠ w.getVert 2 := by
    exact fun eq => (by decide : (0 : ℕ) ≠ 2)
      (cycle.getVert_injOn' (by simp [length]) (by simp [length]) eq)
  have opposite' : w.getVert 1 ≠ w.getVert 3 := by
    exact fun eq => (by decide : (1 : ℕ) ≠ 3)
      (cycle.getVert_injOn' (by simp [length]) (by simp [length]) eq)
  have e₀ : (pathIncidenceGraph paths).Adj a (w.getVert 1) := by
    simpa only [SimpleGraph.Walk.getVert_zero] using w.adj_getVert_succ (i := 0) (by omega)
  have e₁ := w.adj_getVert_succ (i := 1) (by omega)
  have e₂ := w.adj_getVert_succ (i := 2) (by omega)
  have e₃ : (pathIncidenceGraph paths).Adj (w.getVert 3) a := by
    have edge := w.adj_getVert_succ (i := 3) (by omega)
    have endVertex : w.getVert 4 = a := by rw [← length, SimpleGraph.Walk.getVert_length]
    rw [endVertex] at edge
    exact edge
  rw [SimpleGraph.Walk.getVert_zero] at opposite
  cases a with
  | inl i =>
    cases first : w.getVert 1 with
    | inl _ => rw [first] at e₀; exact e₀.elim
    | inr u =>
      cases next : w.getVert 2 with
      | inr _ => rw [first,next] at e₁; exact e₁.elim
      | inl j =>
        cases last : w.getVert 3 with
        | inl _ => rw [next,last] at e₂; exact e₂.elim
        | inr v =>
          rw [next] at opposite
          rw [first,last] at opposite'
          rw [first] at e₀
          rw [first,next] at e₁
          rw [next,last] at e₂
          rw [last] at e₃
          exact opposite' (congrArg Sum.inr (unique (fun eq => opposite (congrArg Sum.inl eq)) e₀ e₁ e₃ e₂))
  | inr u =>
    cases first : w.getVert 1 with
    | inr _ => rw [first] at e₀; exact e₀.elim
    | inl i =>
      cases next : w.getVert 2 with
      | inl _ => rw [first,next] at e₁; exact e₁.elim
      | inr v =>
        cases last : w.getVert 3 with
        | inr _ => rw [next,last] at e₂; exact e₂.elim
        | inl j =>
          rw [next] at opposite
          rw [first,last] at opposite'
          rw [first] at e₀
          rw [first,next] at e₁
          rw [next,last] at e₂
          rw [last] at e₃
          exact opposite (congrArg Sum.inr (unique (fun eq => opposite' (congrArg Sum.inl eq)) e₀ e₃ e₁ e₂))

/-- Unique intersections force all incidence cycles to have length at
least six. Thus there are no short pairs through cutoff five. -/
theorem pathIncidenceGraph_no_short_pairs_five_of_unique_rows {I V : Type*}
    (paths : I → List V)
    (unique : ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v) :
    NoShortCyclePair (pathIncidenceGraph paths) 5 := by
  intro a x y xc yc _
  have long (w : (pathIncidenceGraph paths).Walk a a) (cycle : w.IsCycle) : 6 ≤ w.length := by
    obtain ⟨z, even⟩ := pathIncidenceGraph_closed_walk_even w
    have min := cycle.three_le_length
    have notFour := pathIncidenceGraph_no_square_of_unique_rows paths unique w cycle
    omega
  have first := long x xc
  have second := long y yc
  omega

/-- When distinct supports meet in at most one label, one row per
long support retains at least half the incidences and leaves no short
cycle pairs through cutoff five. -/
theorem exists_retained_no_short_pairs_of_equal_or_small_overlap {p k : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (paths : Fin p → List V)
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (SourceAudit.BeforeIn paths) k)
    (two : 2 ≤ k)
    (overlap : ∀ i j, (paths i).toFinset ≠ (paths j).toFinset →
      ((paths i).toFinset ∩ (paths j).toFinset).card ≤ 1) :
    ∃ kept : Fin p → List V,
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ i, ∃ j, (kept j).toFinset = (paths i).toFinset) ∧
      HalfBridgeFree (SourceAudit.BeforeIn kept) k ∧
      (∑ i, (paths i).length) ≤ 2*(∑ i, (kept i).length) ∧
      NoShortCyclePair (pathIncidenceGraph kept) 5 := by
  obtain ⟨kept, sub, support, unique, mass⟩ :=
    exists_unique_intersection_rows_of_equal_or_small_overlap paths simple free two overlap
  refine ⟨kept, sub, support, localOrderAdmissible_of_sublist (half := true) simple sub free, mass, ?_⟩
  apply pathIncidenceGraph_no_short_pairs_five_of_unique_rows kept
  intro i j different u v ui uj vi vj
  exact card_le_one_iff.mp (unique i j different)
    (mem_inter.mpr ⟨List.mem_toFinset.mpr ui, List.mem_toFinset.mpr uj⟩)
    (mem_inter.mpr ⟨List.mem_toFinset.mpr vi, List.mem_toFinset.mpr vj⟩)

end OnlineReachabilityPreservers
