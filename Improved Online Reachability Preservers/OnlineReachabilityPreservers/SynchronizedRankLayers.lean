import OnlineReachabilityPreservers.FrozenClippingMarginAudit
import OnlineReachabilityPreservers.RepeatedRegularPaths

/-! Keep incidences in disjoint layers cut at synchronized ranks. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Partition a square regular-prefix family into equal rank intervals.
Every interval is copied to a separate layer. Each original incidence
belongs to exactly one such interval, and all full exclusions through
the given cutoff are preserved. -/
theorem disjoint_equal_rank_layers {n count width cutoff : ℕ}
    (paths : Fin n → List (Fin n)) (widthLarge : 2 ≤ width)
    (simple : ∀ i, (paths i).Nodup)
    (length : ∀ i, (paths i).length = count * width)
    (free : BridgeFree (Before paths) (max cutoff 2))
    (prefixDegree : ∀ t ≤ count * width, ∀ v,
      (occurrences (fun i => ((paths i).take t).toFinset) v).card = t) :
    ∃ split : Fin (count * n) → List (Fin (count * n)),
      Function.Injective split ∧ (∀ i, split i ≠ [] ∧ (split i).Nodup) ∧
      BridgeFree (Before split) cutoff ∧
      (∀ i, (split i).length = width) ∧
      (∀ v, (occurrences (fun i => (split i).toFinset) v).card = width) ∧
      (∑ i, (split i).length) = n * (count * width) ∧
      ∀ (c : Fin count) (i : Fin n), split (finProdFinEquiv (c,i)) =
        (((paths i).drop (c.val * width)).take width).map (fun v => finProdFinEquiv (c,v)) := by
  let layers (c : Fin count) (i : Fin n) := ((paths i).drop (c.val * width)).take width
  have endpoint (c : Fin count) : c.val * width + width ≤ count * width := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right width c.isLt
  have sub (c : Fin count) (i : Fin n) : (layers c i).Sublist (paths i) :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have layerLength (c : Fin count) (i : Fin n) : (layers c i).length = width := by
    simp only [layers,List.length_take,List.length_drop,length]
    have := endpoint c
    omega
  have layerSimple (c : Fin count) (i : Fin n) := (sub c i).nodup (simple i)
  have layerFree (c : Fin count) : BridgeFree (Before (layers c)) (max cutoff 2) := by
    intro d short
    refine ⟨fun b => (free short).false ?_⟩
    exact b.mapVertices id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (simple i) (sub c i) step)
  have layerDistinct (c : Fin count) : Function.Injective (layers c) := by
    intro i j same
    by_contra apart
    have zero : 0 < (layers c i).length := by rw [layerLength]; omega
    have one : 1 < (layers c i).length := by rw [layerLength]; omega
    let x := (layers c i)[0]
    let y := (layers c i)[1]
    have step : Before (layers c) i x y := by
      refine ⟨List.getElem_mem zero,List.getElem_mem one,?_⟩
      dsimp [x,y]
      rw [(layerSimple c i).idxOf_getElem,(layerSimple c i).idxOf_getElem]
      decide
    have step' : Before (layers c) j x y := by
      simpa only [SourceAudit.BeforeIn,← same] using step
    exact no_parallel_list_steps (layerFree c).halfFree (le_max_right _ _) apart step step'
  have layerDegree (c : Fin count) (v : Fin n) :
      (occurrences (fun i => (layers c i).toFinset) v).card = width := by
    let start := c.val * width
    let previous := occurrences (fun i => ((paths i).take start).toFinset) v
    let current := occurrences (fun i => (layers c i).toFinset) v
    have append (i : Fin n) : (paths i).take (start + width) = (paths i).take start ++ layers c i :=
      List.take_add
    have apart : Disjoint previous current := by
      apply Finset.disjoint_left.mpr
      intro i old new
      have prefixSimple := (List.take_sublist (start + width) (paths i)).nodup (simple i)
      rw [append] at prefixSimple
      have oldOn : v ∈ (paths i).take start := List.mem_toFinset.mp
        ((mem_occurrences (marks := fun j => ((paths j).take start).toFinset) (i := i)).mp old)
      have newOn : v ∈ layers c i := List.mem_toFinset.mp
        ((mem_occurrences (marks := fun j => (layers c j).toFinset) (i := i)).mp new)
      exact List.disjoint_left.mp (List.nodup_append'.mp prefixSimple).2.2 oldOn newOn
    have union : previous ∪ current =
        occurrences (fun i => ((paths i).take (start + width)).toFinset) v := by
      ext i
      simp only [previous,current,Finset.mem_union,mem_occurrences,List.mem_toFinset,append,List.mem_append]
    have atStart : previous.card = start := prefixDegree _ (by have := endpoint c; omega) v
    have atEnd : (previous ∪ current).card = start + width := by
      rw [union]
      exact prefixDegree _ (endpoint c) v
    rw [Finset.card_union_of_disjoint apart,atStart] at atEnd
    exact Nat.add_left_cancel atEnd
  have valid (c : Fin count) (i : Fin n) : layers c i ≠ [] ∧ (layers c i).Nodup := by
    refine ⟨List.length_pos_iff.mp ?_,layerSimple c i⟩
    rw [layerLength]
    omega
  let split := disjointRectangularPathLayers layers
  obtain ⟨distinct,splitValid,splitFree,splitLength,splitDegree⟩ :=
    disjointRectangularPathLayers_regular layers layerDistinct valid
      (fun c _ h => layerFree c (h.trans (le_max_left _ _))) layerLength layerDegree
  refine ⟨split,distinct,splitValid,splitFree,splitLength,splitDegree,?_,?_⟩
  · calc
      _ = ∑ _ : Fin (count * n), width := Finset.sum_congr rfl (fun i _ => splitLength i)
      _ = _ := by simp; ring
  · intro c i
    simp [split,disjointRectangularPathLayers,layers]

/-- For the padded regular-core examples, splitting rows and copying
vertices at the same ranks keeps the entire core within both original
budgets. All four caps refer to the original averages. -/
theorem exists_fullFree_padded_core_cleaned_by_rank_layers (t cutoff : ℕ) (large : 2 ≤ t) :
    ∃ b : ℕ, 0 < b ∧ ∃ core : Fin b → List (Fin b),
      let paths := disjointSingletonPadding core (t * b)
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) cutoff ∧ (∑ i, (paths i).length) = t * (b + t * b) ∧
      ∃ split : Fin (t * b) → List (Fin (t * b)),
        Function.Injective split ∧ (∀ i, split i ≠ [] ∧ (split i).Nodup) ∧
        BridgeFree (Before split) cutoff ∧
        frozenListCaps (b + t * b) (b + t * b) (t * (b + t * b)) split ∧
        (∑ i, (split i).length) = t ^ 2 * b ∧
        2 * (∑ i, (paths i).length) ≤ 3 * (∑ i, (split i).length) ∧
        ∀ (c : Fin t) (i : Fin b), split (finProdFinEquiv (c,i)) =
          (((core i).drop (c.val * t)).take t).map (fun v => finProdFinEquiv (c,v)) := by
  have coreWidth : 2 ≤ t ^ 2 := by nlinarith
  obtain ⟨b,positive,_,core,distinct,valid,free,length,degree,_,prefixes⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes (t ^ 2) (max cutoff 2) coreWidth
  obtain ⟨origDistinct,origValid,origFree,_,_,_,_,origMass⟩ :=
    disjointSingletonPadding_regularCore (m := t * b) core positive (by positivity) distinct
      valid (k := cutoff) (fun _ h => free (h.trans (le_max_left _ _))) length degree
  obtain ⟨split,newDistinct,newValid,newFree,newLength,newDegree,newMass,equalRank⟩ :=
    disjoint_equal_rank_layers (count := t) (width := t) core large (fun i => (valid i).2)
      (by simpa only [pow_two] using length) free (by simpa only [pow_two] using prefixes)
  let budget := b + t * b
  have realPos : 0 < (budget : ℝ) := by exact_mod_cast (by dsimp [budget]; omega : 0 < budget)
  have lower : ((t * budget : ℕ) : ℝ) / (4 * (budget : ℝ)) ≤ (t : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ t by positivity) realPos.le]
  have upper : (t : ℝ) ≤ 4 * ((t * budget : ℕ) : ℝ) / (budget : ℝ) := by
    apply (le_div_iff₀ realPos).mpr
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ t by positivity) realPos.le]
  have firstMass : (∑ i, (disjointSingletonPadding core (t * b) i).length) = t * (b + t * b) := by
    rw [origMass]
    ring
  have secondMass : (∑ i, (split i).length) = t ^ 2 * b := by
    rw [newMass]
    ring
  refine ⟨b,positive,core,origDistinct,origValid,origFree,firstMass,
    split,newDistinct,newValid,newFree,?_,secondMass,?_,equalRank⟩
  · exact ⟨fun v => by rw [newDegree]; exact ⟨lower,upper⟩,
      fun i => by rw [newLength]; exact ⟨lower,upper⟩⟩
  · rw [firstMass,secondMass]
    calc
      _ = 2 * (t * b) + 2 * (t ^ 2 * b) := by ring
      _ ≤ t ^ 2 * b + 2 * (t ^ 2 * b) := by
        apply Nat.add_le_add_right
        rw [show 2 * (t * b) = (2*t)*b by ring]
        exact Nat.mul_le_mul_right b (by nlinarith)
      _ = _ := by ring

end OnlineReachabilityPreservers
