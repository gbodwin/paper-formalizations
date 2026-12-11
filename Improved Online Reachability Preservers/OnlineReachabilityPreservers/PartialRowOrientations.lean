import OnlineReachabilityPreservers.OppositeOrientationFullThree

/-! Keep the reverse row only at chosen indices. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Add the reverse rows at an arbitrary subset of the original
indices. The exact extra degree of a label counts the selected
original rows containing it. -/
theorem full_three_rows_with_selected_reverse_orientations {n p length : ℕ}
    (rows : Fin p → List (Fin n)) (reverse : Finset (Fin p))
    (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length) (lengths : ∀ i, (rows i).length = length)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (triangle : IncidenceNoTriangle (fun i v => v ∈ rows i)) :
    ∃ out : Fin (p+reverse.card) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) 3 ∧
      (∑ i, (out i).length) = (p+reverse.card)*length ∧
      ∀ v, (occurrences (fun i => (out i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card +
          ((occurrences (fun i => (rows i).toFinset) v) ∩ reverse).card := by
  classical
  let Row := Fin p ⊕ ↥reverse
  let label : Row ≃ Fin (p+reverse.card) := Fintype.equivFinOfCardEq (by simp [Row, Fintype.card_sum])
  let tag : Row → Fin p × Bool := Sum.elim (fun i => (i,false)) (fun i => (i.val,true))
  have tagInjective : Function.Injective tag := by
    intro a b eq
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (congrArg Prod.fst eq)
      | inr j => cases (show false = true from congrArg Prod.snd eq)
    | inr i =>
      cases b with
      | inl j => cases (show true = false from congrArg Prod.snd eq)
      | inr j => exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst eq))
  let out (i : Fin (p+reverse.card)) := bothRowOrientations rows (tag (label.symm i))
  have longRows (i) : 2 ≤ (rows i).length := (lengths i).symm ▸ long
  have distinct : Function.Injective out :=
    (bothRowOrientations_injective simple longRows pair).comp (tagInjective.comp label.symm.injective)
  have valid (i) : (out i).Nodup ∧ (out i).length = length :=
    ⟨bothRowOrientations_simple simple _, by simp [out, lengths]⟩
  have free : BridgeFree (Before out) 3 := by
    intro d fits
    refine ⟨fun bridge => (bothRowOrientations_full_three simple pair triangle fits).false ?_⟩
    exact bridge.mapPaths (tag ∘ label.symm) (tagInjective.comp label.symm.injective) (fun _ _ _ cmp => cmp)
  refine ⟨out, distinct, valid, free, by simp [fun i => (valid i).2], ?_⟩
  intro v
  let occ := occurrences (fun i => (rows i).toFinset) v
  let outOcc := occurrences (fun i => (out i).toFinset) v
  let score (i : Fin p) : ℕ := if i ∈ occ then 1 else 0
  have census : outOcc.card = ∑ i, if i ∈ outOcc then (1 : ℕ) else 0 := by
    rw [← sum_filter]
    simp
  have hit (r : Row) : label r ∈ outOcc ↔ (tag r).1 ∈ occ := by
    simp [outOcc, out, occ, mem_occurrences, mem_bothRowOrientations]
  rw [census, ← Equiv.sum_comp label, Fintype.sum_sum_type]
  change (∑ i : Fin p, if label (.inl i) ∈ outOcc then (1 : ℕ) else 0) +
    (∑ i : ↥reverse, if label (.inr i) ∈ outOcc then (1 : ℕ) else 0) = _
  simp only [hit, tag, Sum.elim_inl, Sum.elim_inr]
  change (∑ i : Fin p, score i) + (∑ i : ↥reverse, score i.val) = _
  have first : (∑ i : Fin p, score i) = occ.card := by
    simp only [score]
    rw [← sum_filter]
    simp
  have second : (∑ i : ↥reverse, score i.val) = (occ ∩ reverse).card := by
    rw [← Finset.sum_subtype reverse (p := fun i => i ∈ reverse) (fun _ => Iff.rfl) score]
    simp only [score]
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    simp
  rw [first, second]


/-- Reverse all rows in any prescribed number of groups. Equal-size
groups and exactly one incidence per point and group make the new
degree regular. -/
theorem full_three_rows_add_reversed_groups {n p length degree groupSize extras : ℕ}
    (rows : Fin p → List (Fin n)) (group : Fin p → Fin degree)
    (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length) (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (triangle : IncidenceNoTriangle (fun i v => v ∈ rows i))
    (groupCount : ∀ g, (univ.filter (fun i => group i = g)).card = groupSize)
    (groupHit : ∀ v g, ∃! i, group i = g ∧ v ∈ rows i) (fits : extras ≤ degree) :
    ∃ out : Fin (p+extras*groupSize) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) 3 ∧
      (∑ i, (out i).length) = (p+extras*groupSize)*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = degree+extras) := by
  classical
  let embed : Fin extras ↪ Fin degree := ⟨Fin.castLE fits, Fin.castLE_injective _⟩
  let groups := univ.map embed
  let reverse := univ.filter (fun i => group i ∈ groups)
  have groupsCard : groups.card = extras := by simp [groups]
  have reverseCard : reverse.card = extras*groupSize := by
    calc
      _ = ∑ g ∈ groups, (reverse.filter (fun i => group i = g)).card :=
        card_eq_sum_card_fiberwise (f := group) (t := groups) (fun _ h => (mem_filter.mp h).2)
      _ = ∑ _g ∈ groups, groupSize := by
        apply sum_congr rfl
        intro g member
        have exactFiber : reverse.filter (fun i => group i = g) = univ.filter (fun i => group i = g) := by
          ext i
          simp only [reverse, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          intro same
          simpa only [same] using member
        rw [exactFiber, groupCount]
      _ = _ := by simp [groupsCard]
  have extra (v : Fin n) : ((occurrences (fun i => (rows i).toFinset) v) ∩ reverse).card = extras := by
    rw [← groupsCard]
    have selected (i : Fin p) :
        i ∈ (occurrences (fun i => (rows i).toFinset) v) ∩ reverse ↔ v ∈ rows i ∧ group i ∈ groups := by
      simp [reverse, mem_occurrences]
    apply card_bij (fun i _ => group i)
    · intro i on
      exact (selected i).mp on |>.2
    · intro i on j on' same
      obtain ⟨k, _, only⟩ := groupHit v (group j)
      exact (only i ⟨same, ((selected i).mp on).1⟩).trans (only j ⟨rfl, ((selected j).mp on').1⟩).symm
    · intro g on
      obtain ⟨i, ⟨ofGroup, ofRow⟩, _⟩ := groupHit v g
      exact ⟨i, (selected i).mpr ⟨ofRow, ofGroup.symm ▸ on⟩, ofGroup⟩
  rw [← reverseCard]
  obtain ⟨out, distinct, valid, free, mass, outDegree⟩ :=
    full_three_rows_with_selected_reverse_orientations rows reverse simple long lengths pair triangle
  exact ⟨out, distinct, valid, free, mass, fun v => by rw [outDegree, degrees, extra]⟩

end OnlineReachabilityPreservers
