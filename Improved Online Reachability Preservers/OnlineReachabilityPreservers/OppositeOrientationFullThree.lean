import OnlineReachabilityPreservers.FullSevenMirrorMiddle
import OnlineReachabilityPreservers.IncidenceFullThree
import OnlineReachabilityPreservers.IncidenceGirthCleaning
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-! Keeping both directions of rows with no short incidence cycles. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Keep a forward and a reverse copy for each original row. -/
def bothRowOrientations {I V : Type*} (rows : I → List V) : I × Bool → List V
  | (i,false) => rows i
  | (i,true) => (rows i).reverse

@[simp] theorem mem_bothRowOrientations {I V : Type*} (rows : I → List V) (i : I × Bool)
    (v : V) : v ∈ bothRowOrientations rows i ↔ v ∈ rows i.1 := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [bothRowOrientations]

@[simp] theorem length_bothRowOrientations {I V : Type*} (rows : I → List V) (i : I × Bool) :
    (bothRowOrientations rows i).length = (rows i.1).length := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [bothRowOrientations]

theorem bothRowOrientations_simple {I V : Type*} {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) (i : I × Bool) : (bothRowOrientations rows i).Nodup := by
  rcases i with ⟨i,b⟩
  cases b <;> simpa [bothRowOrientations] using simple i

private theorem before_in_reversed_row {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I}
    (simple : (rows i).Nodup) {x y : V}
    (step : Before (fun r => (rows r).reverse) i x y) : Before rows i y x := by
  have xOn : x ∈ rows i := List.mem_reverse.mp step.1
  have yOn : y ∈ rows i := List.mem_reverse.mp step.2.1
  refine ⟨yOn,xOn,?_⟩
  have xFit := List.idxOf_lt_length_of_mem xOn
  have yFit := List.idxOf_lt_length_of_mem yOn
  have reverse : (rows i).reverse.idxOf x < (rows i).reverse.idxOf y := step.2.2
  rw [list_idxOf_reverse_of_nodup simple xOn, list_idxOf_reverse_of_nodup simple yOn] at reverse
  exact (show (rows i).idxOf y < (rows i).idxOf x by omega)

private theorem oriented_pair_eq {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) {i j : I × Bool} (parents : i.1 = j.1)
    {x y : V} (a : Before (bothRowOrientations rows) i x y)
    (b : Before (bothRowOrientations rows) j x y) : i = j := by
  rcases i with ⟨i,e⟩
  rcases j with ⟨j,f⟩
  change i = j at parents
  subst j
  cases e <;> cases f
  · rfl
  · exact (a.2.2.asymm (before_in_reversed_row (simple i) b).2.2).elim
  · exact (b.2.2.asymm (before_in_reversed_row (simple i) a).2.2).elim
  · rfl

/-- Taking both orientations preserves full-three exclusion when the
underlying rows have unique pair incidences and no incidence triangle. -/
theorem bothRowOrientations_full_three {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (triangle : IncidenceNoTriangle (fun i v => v ∈ rows i)) :
    BridgeFree (Before (bothRowOrientations rows)) 3 := by
  have present {i : I × Bool} {x y : V} (step : Before (bothRowOrientations rows) i x y) :
      x ∈ rows i.1 ∧ y ∈ rows i.1 :=
    ⟨(mem_bothRowOrientations rows i x).mp step.1, (mem_bothRowOrientations rows i y).mp step.2.1⟩
  intro d size
  refine ⟨fun h => ?_⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · have a := present h.riverStep
    have b := present (h.arcStep 0)
    have equal := pair (listBefore_ne h.riverStep) a.1 a.2 b.1 b.2
    exact h.river_ne_arc 0 (oriented_pair_eq simple equal h.riverStep (h.arcStep 0))
  · let a := h.arc 0
    let b := h.arc 1
    let r := h.river
    have ab : a ≠ b := h.distinctArcs.ne (by decide : (0 : Fin 2) ≠ 1)
    have ra : r ≠ a := h.river_ne_arc 0
    have rb : r ≠ b := h.river_ne_arc 1
    have xz : h.vertex 0 ≠ h.vertex 2 := listBefore_ne h.riverStep
    have xy : h.vertex 0 ≠ h.vertex 1 := listBefore_ne (h.arcStep 0)
    have yz : h.vertex 1 ≠ h.vertex 2 := listBefore_ne (h.arcStep 1)
    obtain ⟨ax,ay⟩ := present (h.arcStep 0)
    obtain ⟨by_,bz⟩ := present (h.arcStep 1)
    obtain ⟨rx,rz⟩ := present h.riverStep
    have impossible (sameA : r.1 = a.1) (sameB : r.1 = b.1) : False := by
      have raBit : r.2 ≠ a.2 := fun eq => ra (Prod.ext sameA eq)
      have rbBit : r.2 ≠ b.2 := fun eq => rb (Prod.ext sameB eq)
      have abBit : a.2 ≠ b.2 := fun eq => ab (Prod.ext (sameA.symm.trans sameB) eq)
      exact (by decide : ∀ a b r : Bool, r ≠ a → r ≠ b → a ≠ b → False) _ _ _ raBit rbBit abBit
    by_cases a_eq_b : a.1 = b.1
    · have r_eq_a : r.1 = a.1 := pair xz rx rz ax (a_eq_b.symm ▸ bz)
      exact impossible r_eq_a (r_eq_a.trans a_eq_b)
    by_cases r_eq_a : r.1 = a.1
    · exact impossible r_eq_a (pair yz (r_eq_a.symm ▸ ay) rz by_ bz)
    by_cases r_eq_b : r.1 = b.1
    · exact impossible (pair xy rx (r_eq_b.symm ▸ by_) ax ay) r_eq_b
    exact triangle a_eq_b r_eq_a r_eq_b xy yz xz ax ay by_ bz rx rz

theorem bothRowOrientations_injective {I V : Type*} [DecidableEq V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup) (long : ∀ i, 2 ≤ (rows i).length)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i)) :
    Function.Injective (bothRowOrientations rows) := by
  intro i j eq
  let doubled := bothRowOrientations rows
  have enough : 2 ≤ (doubled i).length := by simpa [doubled] using long i.1
  let x := (doubled i)[0]'(by omega)
  let y := (doubled i)[1]'(by omega)
  have xOn : x ∈ doubled i := List.getElem_mem _
  have yOn : y ∈ doubled i := List.getElem_mem _
  have step : Before doubled i x y := by
    refine ⟨xOn,yOn,?_⟩
    dsimp [SourceAudit.BeforeIn,x,y]
    have nodup : (doubled i).Nodup := bothRowOrientations_simple simple i
    rw [nodup.idxOf_getElem 0 (by omega), nodup.idxOf_getElem 1 (by omega)]
    decide
  change doubled i = doubled j at eq
  have other : Before doubled j x y := by simpa only [SourceAudit.BeforeIn, ← eq] using step
  have parent : i.1 = j.1 := pair (listBefore_ne step)
    ((mem_bothRowOrientations rows i x).mp xOn) ((mem_bothRowOrientations rows i y).mp yOn)
    ((mem_bothRowOrientations rows j x).mp other.1) ((mem_bothRowOrientations rows j y).mp other.2.1)
  exact oriented_pair_eq simple parent step other

private theorem exists_rowOrientation_before {I V : Type*} [DecidableEq V] {rows : I → List V}
    {i : I} (simple : (rows i).Nodup) {x y : V} (xOn : x ∈ rows i) (yOn : y ∈ rows i)
    (apart : x ≠ y) :
    ∃ orientation : Bool, Before (bothRowOrientations rows) (i,orientation) x y := by
  rcases listBefore_total xOn yOn apart with forward | backward
  · exact ⟨false,forward⟩
  · refine ⟨true,?_⟩
    have reversedSimple : ((fun r => (rows r).reverse) i).Nodup := List.nodup_reverse.mpr simple
    have step : Before (fun r => ((rows r).reverse).reverse) i y x := by
      simpa only [SourceAudit.BeforeIn,List.reverse_reverse] using backward
    exact before_in_reversed_row reversedSimple step

/-- Unique pair incidences and triangle exclusion characterize when both
orientations of every simple row together exclude full bridges through three. -/
theorem bothRowOrientations_full_three_iff {I V : Type*} [DecidableEq V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup) :
    BridgeFree (Before (bothRowOrientations rows)) 3 ↔
      IncidencePairUnique (fun i v => v ∈ rows i) ∧ IncidenceNoTriangle (fun i v => v ∈ rows i) := by
  refine ⟨?_,fun ⟨pair,triangle⟩ => bothRowOrientations_full_three simple pair triangle⟩
  intro free
  constructor
  · intro a b x y apart ax ay bx by_
    by_contra different
    obtain ⟨left,arc⟩ := exists_rowOrientation_before (simple a) ax ay apart
    obtain ⟨right,river⟩ := exists_rowOrientation_before (simple b) bx by_ apart
    let bridge : Bridge (Before (bothRowOrientations rows)) 0 :=
      ⟨![x,y],![(a,left)],(b,right),
        by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all,
        by intro i j _; fin_cases i; fin_cases j; rfl,
        by intro i; fin_cases i; exact fun eq => different (congrArg Prod.fst eq).symm,
        river,by intro i; fin_cases i; exact arc⟩
    exact (free (by decide : 0+2≤3)).elim bridge
  · intro a b r x y z ab ra rb xy yz xz ax ay by_ bz rx rz
    obtain ⟨first,left⟩ := exists_rowOrientation_before (simple a) ax ay xy
    obtain ⟨last,right⟩ := exists_rowOrientation_before (simple b) by_ bz yz
    obtain ⟨direct,river⟩ := exists_rowOrientation_before (simple r) rx rz xz
    let bridge := threeListBridge
      (fun eq => ab (congrArg Prod.fst eq))
      (fun eq => ra (congrArg Prod.fst eq))
      (fun eq => rb (congrArg Prod.fst eq)) left right river
    exact (free (by decide : 1+2≤3)).elim bridge

/-- With sufficiently large incidence girth, the same two orientations
preserve full exclusion through the prescribed cutoff. -/
theorem bothRowOrientations_full_of_incidence_girth {I V : Type*} [DecidableEq V]
    {rows : I → List V} {cutoff : ℕ} (simple : ∀ i, (rows i).Nodup)
    (girth : ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph rows).egirth) :
    BridgeFree (Before (bothRowOrientations rows)) cutoff := by
  intro d fits
  refine ⟨fun b => ?_⟩
  have same := b.owners_eq_river_of_egirth Prod.fst
    (fun {i x} on => (mem_bothRowOrientations rows i x).mp on) fits girth
  by_cases zero : d = 0
  · subst d
    exact b.river_ne_arc 0
      (oriented_pair_eq simple (same 0).symm b.riverStep (b.arcStep 0))
  let a : Fin (d+1) := ⟨0,by omega⟩
  let c : Fin (d+1) := ⟨1,by omega⟩
  have ac : a ≠ c := by
    intro eq
    have val := congrArg Fin.val eq
    simp [a,c] at val
  have raBit : b.river.2 ≠ (b.arc a).2 := fun eq =>
    b.river_ne_arc a (Prod.ext (same a).symm eq)
  have rcBit : b.river.2 ≠ (b.arc c).2 := fun eq =>
    b.river_ne_arc c (Prod.ext (same c).symm eq)
  have acBit : (b.arc a).2 ≠ (b.arc c).2 := fun eq =>
    b.distinctArcs.ne ac (Prod.ext ((same a).trans (same c).symm) eq)
  exact (by decide : ∀ a c r : Bool, r ≠ a → r ≠ c → a ≠ c → False) _ _ _ raBit rcBit acBit

/-- Reindex both orientations of a regular family after proving full exclusion. -/
theorem regular_rows_in_both_orientations {n p length degree cutoff : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length)
    (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (orientedFree : BridgeFree (Before (bothRowOrientations rows)) cutoff) :
    ∃ out : Fin (2*p) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) cutoff ∧
      (∑ i, (out i).length) = 2*p*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps out := by
  classical
  let label := Fintype.equivFinOfCardEq (α := Fin p × Bool)
    (by simp [Nat.mul_comm] : Fintype.card (Fin p × Bool) = 2*p)
  let out (i : Fin (2*p)) := bothRowOrientations rows (label.symm i)
  have outSimple (i) : (out i).Nodup := bothRowOrientations_simple simple _
  have outLengths (i) : (out i).length = length := by simp [out,lengths]
  have injective : Function.Injective out :=
    (bothRowOrientations_injective simple (fun i => (lengths i).symm ▸ long) pair).comp label.symm.injective
  have free : BridgeFree (Before out) cutoff := by
    intro d fits
    refine ⟨fun bridge => (orientedFree fits).elim ?_⟩
    exact bridge.mapPaths label.symm label.symm.injective (fun _ _ _ step => step)
  have outDegree (v) : (occurrences (fun i => (out i).toFinset) v).card = 2*degree := by
    have census : occurrences (fun i => (out i).toFinset) v =
        (occurrences (fun i => (rows i).toFinset) v ×ˢ (univ : Finset Bool)).map label.toEmbedding := by
      ext i
      rw [mem_occurrences,List.mem_toFinset]
      change v ∈ bothRowOrientations rows (label.symm i) ↔ _
      rw [mem_bothRowOrientations]
      simp only [mem_map,mem_product,mem_occurrences,List.mem_toFinset,mem_univ,and_true]
      constructor
      · intro h
        exact ⟨label.symm i,h,label.apply_symm_apply i⟩
      · rintro ⟨j,h,eq⟩
        change label j = i at eq
        simpa only [← eq,Equiv.symm_apply_apply] using h
    rw [census,card_map,card_product,degrees,card_univ,Fintype.card_bool,Nat.mul_comm]
  have caps : listOutputAverageCaps out := by
    apply listOutputAverageCaps_of_widths out outSimple (2*degree) length
    · intro v
      rw [outDegree]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨div_le_self (by positivity) (by norm_num), le_rfl⟩
    · intro i
      rw [outLengths]
      exact ⟨div_le_self (by positivity) (by norm_num),le_rfl⟩
  refine ⟨out,injective,fun i => ⟨outSimple i,outLengths i⟩,free,?_,outDegree,caps⟩
  simp [outLengths]

/-- A regular incidence family can double the row budget, the vertex
degree and the total mass while keeping its row length and full-three exclusion. -/
theorem regular_full_three_rows_in_both_orientations {n p length degree : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length)
    (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (pair : IncidencePairUnique (fun i v => v ∈ rows i))
    (triangle : IncidenceNoTriangle (fun i v => v ∈ rows i)) :
    ∃ out : Fin (2*p) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) 3 ∧
      (∑ i, (out i).length) = 2*p*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps out :=
  regular_rows_in_both_orientations rows simple long lengths degrees pair
    (bothRowOrientations_full_three simple pair triangle)

/-- High incidence girth preserves the cutoff when regular rows are used in both orientations. -/
theorem regular_full_rows_in_both_orientations_of_incidence_girth {n p length degree cutoff : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (long : 2 ≤ length)
    (lengths : ∀ i, (rows i).length = length)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (four : (4 : ℕ∞) < (pathIncidenceGraph rows).egirth)
    (girth : ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph rows).egirth) :
    ∃ out : Fin (2*p) → List (Fin n), Function.Injective out ∧
      (∀ i, (out i).Nodup ∧ (out i).length = length) ∧ BridgeFree (Before out) cutoff ∧
      (∑ i, (out i).length) = 2*p*length ∧
      (∀ v, (occurrences (fun i => (out i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps out := by
  have pair : IncidencePairUnique (fun i v => v ∈ rows i) := by
    intro a b x y xy ax ay bx by_
    by_contra! different
    exact xy (pathIncidenceGraph_unique_intersections_of_egirth four different ax bx ay by_)
  exact regular_rows_in_both_orientations rows simple long lengths degrees pair
    (bothRowOrientations_full_of_incidence_girth simple girth)

/-- At any finite cutoff and width at least two, a regular full-free family
can have exactly twice as many rows as vertices and twice the degree as length. -/
theorem exists_regular_fullFree_rectangular_family_from_both_orientations
    (width cutoff : ℕ) (large : 2 ≤ width) :
    ∃ n : ℕ, 0 < n ∧ Nat.factorial width ≤ n ∧
      ∃ rows : Fin (2*n) → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = width) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = 2*n*width ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = 2*width) ∧
      listOutputAverageCaps rows := by
  obtain ⟨n,nPos,big,seed,_,valid,_,lengths,degrees,girth⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth width cutoff large
  have four : (4 : ℕ∞) < (pathIncidenceGraph seed).egirth :=
    (show (4 : ℕ∞) ≤ ((2*cutoff+4 : ℕ) : ℕ∞) by exact_mod_cast (show 4 ≤ 2*cutoff+4 by omega)).trans_lt girth
  have girth' : ((2*cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph seed).egirth :=
    (show ((2*cutoff : ℕ) : ℕ∞) ≤ ((2*cutoff+4 : ℕ) : ℕ∞) by
      exact_mod_cast (show 2*cutoff ≤ 2*cutoff+4 by omega)).trans_lt girth
  obtain ⟨rows,distinct,outValid,free,mass,outDegree,caps⟩ :=
    regular_full_rows_in_both_orientations_of_incidence_girth seed (fun i => (valid i).2)
      large lengths degrees four girth'
  exact ⟨n,nPos,big,rows,distinct,fun i => ⟨List.length_pos_iff.mp
    ((outValid i).2.symm ▸ (by omega : 0 < width)),(outValid i).1,(outValid i).2⟩,
    free,mass,outDegree,caps⟩

end OnlineReachabilityPreservers
