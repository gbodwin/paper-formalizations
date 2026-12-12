import DirectedFlowCutGap.CompactExactCutLaw
import DirectedFlowCutGap.RationalUpperFactorCertificate
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.ConstrainedRationalSupport

/-! Exhaustive executable construction of a compact rational upper-factor witness. -/
namespace DirectedFlowCutGap.RationalUpperFactorBuild

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalExactEdgeOracle (arcSet arcSet_value candidates checkDemandCut)
open CompactExactCutLaw (Edge rationalWeight solveMasses)
open ConstrainedRationalSupport (constrainingArcs positiveArcs)

structure Witness (n : ℕ) where
  size : ℕ
  cut : Fin size → Finset (Edge n)
  mass : Fin size → ℚ

def Witness.check {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) (witness : Witness n) : Bool :=
  RationalUpperFactorCertificate.check A w k witness.cut witness.mass

private def supportLists {C : Type} (allowed : List C) : (s : ℕ) → List (Fin s → C)
  | 0 => [Fin.elim0]
  | s+1 =>
    let tails := supportLists allowed s
    allowed.flatMap fun c => tails.map (Fin.cons c)

private theorem supportLists_complete {C : Type} (allowed : List C)
    (s : ℕ) (cut : Fin s → C) (eligible : ∀ i, cut i ∈ allowed) :
    cut ∈ supportLists allowed s := by
  induction s with
  | zero =>
    have unique : cut = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [supportLists,unique]
  | succ s ih =>
    rw [supportLists,List.mem_flatMap]
    refine ⟨cut 0,eligible 0,List.mem_map.mpr ⟨Fin.tail cut, ?_,Fin.cons_self_tail _⟩⟩
    exact ih (Fin.tail cut) (fun i => eligible i.succ)

private theorem supportLists_sound {C : Type} (allowed : List C) (s : ℕ) (cut : Fin s → C)
    (found : cut ∈ supportLists allowed s) : ∀ i, cut i ∈ allowed := by
  induction s with
  | zero => intro i; exact Fin.elim0 i
  | succ s ih =>
    rw [supportLists,List.mem_flatMap] at found
    obtain ⟨first,here,rest⟩ := found
    obtain ⟨tail,member,rfl⟩ := List.mem_map.mp rest
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using here
    · simpa only [Fin.cons_succ] using ih tail member j

private theorem findSome_flatMap {A C R : Type} (items : List A) (nested : A → List C)
    (f : C → Option R) :
    (items.flatMap nested).findSome? f = items.findSome? (fun x => (nested x).findSome? f) := by
  induction items with
  | nil => rfl
  | cons x rest ih =>
    rw [List.flatMap_cons,List.findSome?_append,ih,List.findSome?]
    cases (nested x).findSome? f <;> rfl

private def searchSupports {C R : Type} (allowed : List C) :
    (s : ℕ) → ((Fin s → C) → Option R) → Option R
  | 0, f => f Fin.elim0
  | s+1, f => allowed.findSome? fun x => searchSupports allowed s (fun rest => f (Fin.cons x rest))

private theorem searchSupports_eq {C R : Type} (allowed : List C) (s : ℕ) (f : (Fin s → C) → Option R) :
    searchSupports allowed s f = (supportLists allowed s).findSome? f := by
  induction s with
  | zero =>
    simp only [searchSupports,supportLists,List.findSome?]
    cases f Fin.elim0 <;> rfl
  | succ s ih =>
    simp only [searchSupports,supportLists,findSome_flatMap,List.findSome?_map,Function.comp_def,ih]

private def attempt {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) : Option (Witness n) := do
  let mass ← solveMasses (RetainedTapeInput.allPairs n) cut (fun e => k*rationalWeight w e)
  let witness : Witness n := ⟨s,cut,mass⟩
  if witness.check A w k then some witness else none

private theorem attempt_sound {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) (witness : Witness n) (found : attempt A w k cut = some witness) :
    ∃ same : witness.size = s, (∀ i, witness.cut i = cut (Fin.cast same i)) ∧ witness.check A w k = true := by
  unfold attempt at found
  cases solved : solveMasses (RetainedTapeInput.allPairs n) cut (fun e => k*rationalWeight w e) with
  | none => simp [solved] at found
  | some mass =>
    by_cases accepts : (Witness.mk s cut mass).check A w k = true
    · have same : Witness.mk s cut mass = witness := by simpa [solved,accepts] using found
      exact same ▸ ⟨rfl,fun _ => rfl,accepts⟩
    · simp [solved,accepts] at found

private theorem attempt_complete {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (checked : RationalUpperFactorCertificate.check A w k cut mass = true) :
    ∃ witness, attempt A w k cut = some witness := by
  obtain ⟨size,valid,positive,normalized,caps⟩ := of_decide_eq_true checked
  let keys := RetainedTapeInput.allPairs n
  let cap (e : Edge n) : ℚ := k*rationalWeight w e
  have cover (e : Edge n) : e ∈ keys := RetainedTapeInput.mem_allPairs e
  obtain ⟨solution,solved⟩ := Option.isSome_iff_exists.mp
    (CompactExactCutLaw.solveMasses_complete keys cover cut cap mass positive normalized caps)
  obtain ⟨positiveNew,normalizedNew,capsNew⟩ :=
    CompactExactCutLaw.solveMasses_sound keys cover cut cap solution solved
  let witness : Witness n := ⟨s,cut,solution⟩
  have accepts : witness.check A w k = true :=
    decide_eq_true ⟨size,valid,positiveNew,normalizedNew,capsNew⟩
  refine ⟨witness,?_⟩
  unfold attempt
  change (do
    let m ← solveMasses keys cut cap
    let result := Witness.mk s cut m
    if result.check A w k then some result else none) = some witness
  rw [solved]
  change (if witness.check A w k then some witness else none) = some witness
  simp [accepts]

private def zeroArcs {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => RationalEdgeDecomposition.originalWeight A w e = 0

private theorem minimal_certified_support {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (certified : RationalUpperFactorCertificate.check A w k cut mass = true) :
    ∃ reduced : Fin s → Finset (Edge n),
      (∀ i, reduced i ∈ RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w) ∧
      RationalUpperFactorCertificate.check A w k reduced mass = true := by
  obtain ⟨size,valid,nonneg,normal,within⟩ := of_decide_eq_true certified
  have somePos : ∃ j, 0 < mass j := by
    by_contra! allZero
    have upper := Finset.sum_nonpos (s := Finset.univ) (fun i _ => allZero i)
    linarith only [normal,upper]
  obtain ⟨j,positive⟩ := somePos
  let pick (i : Fin s) := if 0 < mass i then i else j
  have pickPos (i : Fin s) : 0 < mass (pick i) := by
    by_cases h : 0 < mass i <;> simp [pick,h,positive]
  let available := candidates A (demands A w) (zeroArcs A w)
  have present (i : Fin s) : cut (pick i) ∈ available := by
    have cutGood := (RationalExactEdgeOracle.checkDemandCut_original_iff A w _).mp (valid (pick i))
    apply (RationalExactEdgeOracle.mem_candidates A (demands A w) _ _).mpr
    refine ⟨cutGood.1,cutGood.2,Finset.disjoint_left.mpr ?_⟩
    intro e included isZero
    have rawZero : RationalEdgeDecomposition.originalWeight A w e = 0 := (Finset.mem_filter.mp isZero).2
    have actual := (mem_graphEdges (graph A) e).mp (cutGood.1 included)
    have castZero : (rationalWeight w e : ℝ) = 0 := by
      rw [CompactExactCutLaw.rationalWeight_eq,← actualEdgeWeight_of_adj (graph A) (weights w) actual,
        ← RationalEdgeDecomposition.originalWeight_eq,rawZero]
      simp
    have ratZero : rationalWeight w e = 0 := by exact_mod_cast castZero
    have weightCap := within e
    rw [ratZero,mul_zero] at weightCap
    have term : mass (pick i) ≤ ∑ u, if e ∈ cut u then mass u else 0 := by
      have bound := Finset.single_le_sum (f := fun u : Fin s => if e ∈ cut u then mass u else 0)
        (fun u _ => by split <;> simp [nonneg u]) (Finset.mem_univ (pick i))
      simpa [included] using bound
    exact (not_lt_of_ge (term.trans weightCap)) (pickPos i)
  choose reduced member subset using fun i => RationalInstanceEdgeFactor.exists_minimal_subset available
    (cut (pick i)) (present i)
  have belongs (i : Fin s) : reduced i ∈ RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w := by
    rw [RationalInstanceEdgeFactor.supportedMinimalCutsLocal_eq]
    exact member i
  refine ⟨reduced,belongs,decide_eq_true ⟨size,?_,nonneg,normal,?_⟩⟩
  · intro i
    have listed := RationalInstanceEdgeFactor.minimalCuts_subset available (member i)
    obtain ⟨actual,cutGood,_⟩ := (RationalExactEdgeOracle.mem_candidates A (demands A w) _ _).mp listed
    exact (RationalExactEdgeOracle.checkDemandCut_original_iff A w _).mpr ⟨actual,cutGood⟩
  · intro e
    apply (Finset.sum_le_sum fun i _ => ?_).trans (within e)
    by_cases positive : 0 < mass i
    · have small : reduced i ⊆ cut i := by simpa [pick,positive] using subset i
      by_cases selected : e ∈ reduced i
      · simp [selected,small selected]
      · simp [selected,apply_ite (fun c : ℚ => 0 ≤ c),nonneg i]
    · have zero : mass i = 0 := le_antisymm (le_of_not_gt positive) (nonneg i)
      simp [zero]

/-- Try only supports no larger than the number of positive arcs with constraining caps plus one. -/
def build {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) : Option (Witness n) :=
  let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w
  (List.range ((constrainingArcs A w k).card+2)).findSome? fun s => searchSupports cuts s (attempt A w k)

private theorem build_eq_search {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) :
    build A w k =
      (List.range ((constrainingArcs A w k).card+2)).findSome? fun s =>
        (supportLists (RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w) s).findSome? (attempt A w k) := by
  simp only [build,searchSupports_eq]

theorem build_constrained_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    {witness : Witness n} (found : build A w k = some witness) :
    witness.size ≤ (constrainingArcs A w k).card+1 ∧ witness.check A w k = true := by
  rw [build_eq_search] at found
  obtain ⟨s,finite,member⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨cut,_,outcome⟩ := List.exists_of_findSome?_eq_some member
  obtain ⟨size,_,checks⟩ := attempt_sound A w k cut witness outcome
  refine ⟨?_,checks⟩
  rw [size]
  exact Nat.le_of_lt_succ (List.mem_range.mp finite)

theorem build_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    {witness : Witness n} (found : build A w k = some witness) :
    witness.size ≤ (arcSet A).card+1 ∧ witness.check A w k = true := by
  have exactResult := build_constrained_spec A w k found
  have cardinal : (constrainingArcs A w k).card ≤ (arcSet A).card :=
    Finset.card_le_card ((Finset.filter_subset _ (positiveArcs A w)).trans (Finset.filter_subset _ (arcSet A)))
  exact ⟨exactResult.1.trans (Nat.add_le_add_right cardinal 1),exactResult.2⟩

theorem build_minimal_support {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    {witness : Witness n} (found : build A w k = some witness) (i : Fin witness.size) :
    witness.cut i ∈ RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w := by
  rw [build_eq_search] at found
  obtain ⟨s,_,member⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨cut,present,outcome⟩ := List.exists_of_findSome?_eq_some member
  obtain ⟨size,data,_⟩ := attempt_sound A w k cut witness outcome
  rw [data i]
  exact supportLists_sound _ _ cut present (Fin.cast size i)

theorem build_none_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) :
    build A w k = none ↔ ¬ HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ) := by
  constructor
  · intro missing valid
    obtain ⟨s,count,cut,mass,_,certified⟩ :=
      ConstrainedRationalSupport.exists_constrained_certificate A w k valid
    have finite : s ∈ List.range ((constrainingArcs A w k).card+2) := by
      rw [List.mem_range]
      omega
    obtain ⟨reduced,casesCut,certifiedReduced⟩ := minimal_certified_support A w k cut mass certified
    have support := supportLists_complete _ _ reduced casesCut
    obtain ⟨witness,available⟩ := attempt_complete A w k reduced mass certifiedReduced
    rw [build_eq_search] at missing
    have noneAtSize := List.findSome?_eq_none_iff.mp missing s finite
    have noneAtCut := List.findSome?_eq_none_iff.mp noneAtSize reduced support
    rw [available] at noneAtCut
    contradiction
  · intro fails
    cases found : build A w k with
    | none => rfl
    | some witness =>
      exact (fails (RationalUpperFactorCertificate.check_sound A w k witness.cut witness.mass
        ((build_spec A w k found).2))).elim

end DirectedFlowCutGap.RationalUpperFactorBuild
