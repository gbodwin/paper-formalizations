import Mathlib.Algebra.Group.Fin.Basic
import OnlineReachabilityPreservers.RegularIncidenceMatchings

/-! Complete bounded incidence degrees on disjoint cyclic copies. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

private theorem exists_regular_cyclic_completion {U : Type*} [Fintype U] [DecidableEq U]
    (adj : U → Finset U) (symmetric : ∀ u v, u ∈ adj v ↔ v ∈ adj u)
    (irreflexive : ∀ u, u ∉ adj u) {count : ℕ} (positive : 0 < count)
    (bounded : ∀ u, (adj u).card ≤ count) :
    ∃ extended : (U × Fin count) → Finset (U × Fin count),
      (∀ a, (extended a).card = count) ∧
      (∀ b, (occurrences extended b).card = count) ∧
      ∀ u v, v ∈ adj u → (v, ⟨0, positive⟩) ∈ extended (u, ⟨0, positive⟩) := by
  classical
  let : NeZero count := ⟨positive.ne'⟩
  have needed (u : U) : ∃ offsets : Finset (Fin count), offsets.card = count - (adj u).card := by
    have fit : count - (adj u).card ≤ (Finset.univ : Finset (Fin count)).card := by simp
    obtain ⟨offsets, _, eq⟩ := exists_subset_card_eq fit
    exact ⟨offsets, eq⟩
  let offsets (u : U) := Classical.choose (needed u)
  have offsetSize (u : U) : (offsets u).card = count - (adj u).card := Classical.choose_spec (needed u)
  let original (a : U × Fin count) := (adj a.1).image (fun v => (v, a.2))
  let padding (a : U × Fin count) := (offsets a.1).image (fun s => (a.1, a.2 + s))
  let reversePadding (a : U × Fin count) := (offsets a.1).image (fun s => (a.1, a.2 - s))
  let extended (a : U × Fin count) := original a ∪ padding a
  have originalSize (a : U × Fin count) : (original a).card = (adj a.1).card :=
    card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)
  have paddingSize (a : U × Fin count) : (padding a).card = count - (adj a.1).card := by
    change ((offsets a.1).image (fun s => (a.1, a.2 + s))).card = _
    rw [card_image_of_injective _ (fun _ _ eq => add_left_cancel (congrArg Prod.snd eq)), offsetSize]
  have reverseSize (a : U × Fin count) : (reversePadding a).card = count - (adj a.1).card := by
    change ((offsets a.1).image (fun s => (a.1, a.2 - s))).card = _
    rw [card_image_of_injective _ _, offsetSize]
    intro x y same
    have eq := congrArg Prod.snd same
    exact neg_injective (add_left_cancel (by simpa only [sub_eq_add_neg] using eq))
  have originalMem (a b : U × Fin count) :
      b ∈ original a ↔ b.1 ∈ adj a.1 ∧ b.2 = a.2 := by
    constructor
    · rintro h
      obtain ⟨v, on, rfl⟩ := mem_image.mp h
      exact ⟨on, rfl⟩
    · rintro ⟨on, same⟩
      exact mem_image.mpr ⟨b.1, on, Prod.ext rfl same.symm⟩
  have separated (a : U × Fin count) (b : Finset (U × Fin count))
      (same : ∀ x ∈ b, x.1 = a.1) : Disjoint (original a) b := by
    apply Finset.disjoint_left.mpr
    intro x old pad
    have incompatible := ((originalMem _ _).mp old).1
    rw [same x pad] at incompatible
    exact irreflexive _ incompatible
  have originalSymm (a b : U × Fin count) : b ∈ original a ↔ a ∈ original b := by
    rw [originalMem, originalMem, symmetric b.1 a.1]
    exact and_congr_right fun _ => eq_comm
  have paddingSymm (a b : U × Fin count) : b ∈ padding a ↔ a ∈ reversePadding b := by
    constructor
    · rintro h
      obtain ⟨s, on, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨s, on, Prod.ext rfl (add_sub_cancel_right _ _)⟩
    · rintro h
      obtain ⟨s, on, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨s, on, Prod.ext rfl (sub_add_cancel _ _)⟩
  have column (b : U × Fin count) : occurrences extended b = original b ∪ reversePadding b := by
    ext a
    simp only [mem_occurrences, extended, mem_union, originalSymm a b, paddingSymm]
  refine ⟨extended, ?_, ?_, ?_⟩
  · intro a
    change (original a ∪ padding a).card = _
    rw [card_union_of_disjoint (separated a (padding a) ?_), originalSize, paddingSize,
      Nat.add_sub_of_le (bounded a.1)]
    intro x h
    obtain ⟨_, _, rfl⟩ := mem_image.mp h
    rfl
  · intro b
    rw [column, card_union_of_disjoint (separated b (reversePadding b) ?_), originalSize, reverseSize,
      Nat.add_sub_of_le (bounded b.1)]
    intro x h
    obtain ⟨_, _, rfl⟩ := mem_image.mp h
    rfl
  · exact fun u v on => mem_union_left _ ((originalMem _ _).mpr ⟨on, rfl⟩)

/-- A simple finite bipartite incidence system of maximum degree at most
`count` has an edge coloring by `count` colors, with no repeated color at
either endpoint. The proof completes a reflected regular graph on cyclic
copies and restricts its perfect matchings back to the original edges. -/
theorem exists_proper_incidence_coloring_of_degree_bound
    {E I V : Type*} [Fintype E] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (row : E → I) (column : E → V) (simple : Function.Injective (fun e => (row e, column e)))
    {count : ℕ} (positive : 0 < count)
    (rowBound : ∀ i, (univ.filter (fun e => row e = i)).card ≤ count)
    (colBound : ∀ v, (univ.filter (fun e => column e = v)).card ≤ count) :
    ∃ color : E → Fin count, ∀ e f, color e = color f →
      (row e = row f ∨ column e = column f) → e = f := by
  classical
  let left (e : E) : I ⊕ V := Sum.inl (row e)
  let right (e : E) : I ⊕ V := Sum.inr (column e)
  let adj : I ⊕ V → Finset (I ⊕ V) := Sum.elim
    (fun i => (univ.filter (fun e => row e = i)).image right)
    (fun v => (univ.filter (fun e => column e = v)).image left)
  have symmetric (u v : I ⊕ V) : u ∈ adj v ↔ v ∈ adj u := by
    cases u <;> cases v <;>
      simp only [adj, Sum.elim_inl, Sum.elim_inr, mem_image, mem_filter, mem_univ, true_and,
        left, right, reduceCtorEq, false_and, Sum.inl.injEq, Sum.inr.injEq, and_comm]
  have irreflexive (u : I ⊕ V) : u ∉ adj u := by
    cases u <;> simp [adj, left, right]
  have bounded (u : I ⊕ V) : (adj u).card ≤ count := by
    cases u with
    | inl i => exact card_image_le.trans (rowBound i)
    | inr v => exact card_image_le.trans (colBound v)
  obtain ⟨extended, rows, columns, preserves⟩ := exists_regular_cyclic_completion adj symmetric irreflexive positive bounded
  obtain ⟨layers, exactNeighbors⟩ :=
    exists_regular_incidence_matching_factorization count extended rows columns
  let src (e : E) : (I ⊕ V) × Fin count := (left e, ⟨0, positive⟩)
  let dst (e : E) : (I ⊕ V) × Fin count := (right e, ⟨0, positive⟩)
  have hit (e : E) : ∃ c : Fin count, layers c (src e) = dst e := by
    have neighbor : right e ∈ adj (left e) :=
      mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    have belongs : dst e ∈ extended (src e) := preserves _ _ neighbor
    rw [← (exactNeighbors (src e)).2] at belongs
    obtain ⟨c, _, eq⟩ := mem_image.mp belongs
    exact ⟨c, eq⟩
  let color (e : E) := Classical.choose (hit e)
  have selected (e : E) : layers (color e) (src e) = dst e := Classical.choose_spec (hit e)
  refine ⟨color, fun e f same shares => ?_⟩
  have sameColor : layers (color e) (src f) = dst f := same.symm ▸ selected f
  apply simple
  rcases shares with sameRow | sameCol
  · have mode : src e = src f := by simp [src, left, sameRow]
    have sameDst := (selected e).symm.trans ((congrArg (layers (color e)) mode).trans sameColor)
    exact Prod.ext sameRow (Sum.inr.inj (congrArg Prod.fst sameDst))
  · have mode : dst e = dst f := by simp [dst, right, sameCol]
    have sameSrc := (layers (color e)).injective ((selected e).trans (mode.trans sameColor.symm))
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst sameSrc)) sameCol

private theorem exists_ranked_incidence_slots {E A : Type*} [Fintype E] [DecidableEq A]
    (owner : E → A) {count : ℕ} (positive : 0 < count) :
    ∃ slot : E → Fin (Fintype.card E + 1), ∀ a s,
      (univ.filter (fun e => (owner e, slot e) = (a, s))).card =
        min count ((univ.filter (fun e => owner e = a)).card - s.val * count) := by
  classical
  let fiber (a : A) := univ.filter (fun e => owner e = a)
  let code (a : A) : ↥(fiber a) ≃ Fin (fiber a).card :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin])
  let rank (e : E) := (code (owner e) ⟨e, by simp [fiber]⟩).val
  have fiberBound (a : A) : (fiber a).card ≤ Fintype.card E :=
    (card_le_card (filter_subset _ _)).trans_eq card_univ
  have rankBound (e : E) : rank e < Fintype.card E :=
    (Fin.isLt (code (owner e) ⟨e, by simp [fiber]⟩)).trans_le (fiberBound _)
  let slot (e : E) : Fin (Fintype.card E + 1) :=
    ⟨rank e / count, (Nat.div_le_self _ _).trans_lt ((rankBound e).trans (Nat.lt_succ_self _))⟩
  have rankCode {a : A} {e : E} (same : owner e = a) :
      rank e = (code a ⟨e, by simp [fiber, same]⟩).val := by
    subst a
    rfl
  refine ⟨slot, fun a s => ?_⟩
  let start := s.val * count
  let width := min count ((fiber a).card - start)
  let recover (q : Fin width) : E := ((code a).symm ⟨start + q.val, by
    have smaller := q.isLt
    dsimp [width] at smaller
    omega⟩).val
  have recoverInj : Function.Injective recover := by
    intro x y eq
    have rankEq := congrArg Fin.val ((code a).symm.injective (Subtype.ext eq))
    change start + x.val = start + y.val at rankEq
    exact Fin.ext (Nat.add_left_cancel rankEq)
  have actual : univ.filter (fun e => (owner e, slot e) = (a, s)) = univ.image recover := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro eq
      have ownerEq : owner e = a := congrArg Prod.fst eq
      have quotient : rank e / count = s.val := congrArg Fin.val (congrArg Prod.snd eq)
      let item : ↥(fiber a) := ⟨e, by simp [fiber, ownerEq]⟩
      have inFiber : rank e < (fiber a).card := by rw [rankCode ownerEq]; exact Fin.isLt (code a item)
      have fits : start ≤ rank e := (Nat.div_eq_iff positive).mp quotient |>.1
      have decomp : rank e % count + start = rank e := by
        have gaps := Nat.mod_add_div (rank e) count
        rwa [quotient, mul_comm count] at gaps
      have rem : rank e % count < width := by
        dsimp [width]
        exact lt_min (Nat.mod_lt _ positive) (by omega)
      refine ⟨⟨rank e % count, rem⟩, ?_⟩
      have rankEq : (⟨start + rank e % count, by omega⟩ : Fin (fiber a).card) = code a item := by
        apply Fin.ext
        change start + rank e % count = (code a item).val
        rw [← rankCode ownerEq]
        omega
      change ((code a).symm ⟨start + rank e % count, by omega⟩).val = e
      rw [rankEq, Equiv.symm_apply_apply]
    · rintro ⟨q, rfl⟩
      have ownerEq : owner (recover q) = a := (mem_filter.mp ((code a).symm ⟨start + q.val, _⟩).property).2
      have rankEq : rank (recover q) = start + q.val := by
        rw [rankCode ownerEq]
        simp [recover]
      have qLt : q.val < count := q.isLt.trans_le (min_le_left _ _)
      refine Prod.ext ownerEq (Fin.ext ?_)
      change rank (recover q) / count = s.val
      rw [rankEq]
      apply (Nat.div_eq_iff positive).mpr
      change start ≤ start + q.val ∧ start + q.val ≤ start + count - 1
      omega
  rw [actual, card_image_of_injective _ recoverInj, card_univ, Fintype.card_fin]

private theorem incidence_color_count_bounds {E A : Type*} [Fintype E] [DecidableEq A]
    (owner : E → A) {count : ℕ} (positive : 0 < count)
    (slot : E → Fin (Fintype.card E + 1)) (color : E → Fin count)
    (sizes : ∀ a s, (univ.filter (fun e => (owner e, slot e) = (a, s))).card =
      min count ((univ.filter (fun e => owner e = a)).card - s.val * count))
    (proper : ∀ e f, color e = color f → (owner e, slot e) = (owner f, slot f) → e = f)
    (a : A) (c : Fin count) :
    let m := (univ.filter (fun e => owner e = a)).card
    let k := (univ.filter (fun e => owner e = a ∧ color e = c)).card
    m / count ≤ k ∧ k ≤ (m + count - 1) / count := by
  classical
  let m := (univ.filter (fun e => owner e = a)).card
  let paint := univ.filter (fun e => owner e = a ∧ color e = c)
  let slots := paint.image (fun e => (slot e).val)
  have slotCount : slots.card = paint.card := by
    apply Finset.card_image_of_injOn
    intro e he f hf eq
    obtain ⟨ae, ce⟩ := (mem_filter.mp he).2
    obtain ⟨af, cf⟩ := (mem_filter.mp hf).2
    exact proper e f (ce.trans cf.symm) (Prod.ext (ae.trans af.symm) (Fin.ext eq))
  have lower : range (m/count) ⊆ slots := by
    intro j hj
    have jLt : j < m/count := mem_range.mp hj
    have ground : m ≤ Fintype.card E :=
      (card_le_card (filter_subset _ _)).trans_eq card_univ
    let s : Fin (Fintype.card E + 1) :=
      ⟨j, jLt.trans (((Nat.div_le_self m count).trans ground).trans_lt (Nat.lt_succ_self _))⟩
    let group := univ.filter (fun e => (owner e, slot e) = (a, s))
    have room : (j + 1)*count ≤ m := (Nat.le_div_iff_mul_le positive).mp jLt
    have whole : group.card = count := by
      change (univ.filter (fun e => (owner e, slot e) = (a, s))).card = _
      rw [sizes]
      change min count (m - j * count) = count
      rw [Nat.add_mul, one_mul] at room
      exact min_eq_left (by omega)
    have colorImage : group.image color = univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn, whole, card_univ, Fintype.card_fin]
      intro e he f hf same
      exact proper e f same (((mem_filter.mp he).2).trans ((mem_filter.mp hf).2).symm)
    obtain ⟨e, inGroup, eq⟩ := mem_image.mp (colorImage.symm ▸ mem_univ c)
    have whereAt := (mem_filter.mp inGroup).2
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst whereAt, eq⟩,
      congrArg Fin.val (congrArg Prod.snd whereAt)⟩
  have upper : slots ⊆ range ((m + count - 1)/count) := by
    intro j hj
    obtain ⟨e, he, eq⟩ := mem_image.mp hj
    have own := (mem_filter.mp he).2.1
    have present : e ∈ univ.filter (fun f => (owner f, slot f) = (a, slot e)) :=
      mem_filter.mpr ⟨mem_univ _, Prod.ext own rfl⟩
    have hasSize := Finset.card_pos.mpr ⟨e, present⟩
    rw [sizes] at hasSize
    change 0 < min count (m-(slot e).val * count) at hasSize
    have fits : (slot e).val * count < m := by omega
    apply mem_range.mpr
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [← eq, Nat.succ_mul]
    omega
  change m/count ≤ paint.card ∧ paint.card ≤ _
  exact ⟨by simpa only [card_range, slotCount] using card_le_card lower,
    by simpa only [card_range, slotCount] using card_le_card upper⟩

/-- With no regularity or divisibility requirement, each endpoint gets
either the floor or the ceiling of its degree divided by `count` in each
color. The colors give a partition of all incidences. -/
theorem exists_equitable_bipartite_incidence_coloring
    {E I V : Type*} [Fintype E] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (row : E → I) (column : E → V) (simple : Function.Injective (fun e => (row e, column e)))
    {count : ℕ} (positive : 0 < count) :
    ∃ color : E → Fin count,
      (∀ i c,
        let m := (univ.filter (fun e => row e = i)).card
        let k := (univ.filter (fun e => row e = i ∧ color e = c)).card
        m / count ≤ k ∧ k ≤ (m + count - 1) / count) ∧
      (∀ v c,
        let m := (univ.filter (fun e => column e = v)).card
        let k := (univ.filter (fun e => column e = v ∧ color e = c)).card
        m / count ≤ k ∧ k ≤ (m + count - 1) / count) := by
  classical
  obtain ⟨left, leftSize⟩ := exists_ranked_incidence_slots row positive
  obtain ⟨right, rightSize⟩ := exists_ranked_incidence_slots column positive
  obtain ⟨color, proper⟩ := exists_proper_incidence_coloring_of_degree_bound
    (fun e => (row e, left e)) (fun e => (column e, right e))
    (fun e f eq => simple (Prod.ext (congrArg (fun x => x.1.1) eq) (congrArg (fun x => x.2.1) eq)))
    positive
    (fun a => (leftSize a.1 a.2).trans_le (min_le_left _ _))
    (fun a => (rightSize a.1 a.2).trans_le (min_le_left _ _))
  exact ⟨color, incidence_color_count_bounds row positive left color leftSize
    (fun e f h same => proper e f h (Or.inl same)),
    incidence_color_count_bounds column positive right color rightSize
      (fun e f h same => proper e f h (Or.inr same))⟩

end OnlineReachabilityPreservers
