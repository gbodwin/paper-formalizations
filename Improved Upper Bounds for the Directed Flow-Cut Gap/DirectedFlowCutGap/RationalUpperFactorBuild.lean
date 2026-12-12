import DirectedFlowCutGap.CompactExactCutLaw
import DirectedFlowCutGap.RationalUpperFactorCertificate

/-! Exhaustive executable construction of a compact rational upper-factor witness. -/
namespace DirectedFlowCutGap.RationalUpperFactorBuild

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalExactEdgeOracle (arcSet arcSet_value candidates checkDemandCut)
open CompactExactCutLaw (Edge rationalWeight solveMasses)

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

private def attempt {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) : Option (Witness n) := do
  let mass ← solveMasses (RetainedTapeInput.allPairs n) cut (fun e => k*rationalWeight w e)
  let witness : Witness n := ⟨s,cut,mass⟩
  if witness.check A w k then some witness else none

private theorem attempt_sound {n s : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (cut : Fin s → Finset (Edge n)) (witness : Witness n) (found : attempt A w k cut = some witness) :
    witness.size = s ∧ witness.check A w k = true := by
  unfold attempt at found
  cases solved : solveMasses (RetainedTapeInput.allPairs n) cut (fun e => k*rationalWeight w e) with
  | none => simp [solved] at found
  | some mass =>
    by_cases accepts : (Witness.mk s cut mass).check A w k = true
    · have same : Witness.mk s cut mass = witness := by simpa [solved,accepts] using found
      exact same ▸ ⟨rfl,accepts⟩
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

/-- Try only supports no larger than the actual-arc bound, using the exact rational mass solver. -/
def build {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) : Option (Witness n) :=
  let cuts := candidates A (demands A w) ∅
  (List.range ((arcSet A).card+2)).findSome? fun s =>
    (supportLists cuts s).findSome? (attempt A w k)

theorem build_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    {witness : Witness n} (found : build A w k = some witness) :
    witness.size ≤ (arcSet A).card+1 ∧ witness.check A w k = true := by
  unfold build at found
  obtain ⟨s,finite,member⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨cut,_,outcome⟩ := List.exists_of_findSome?_eq_some member
  obtain ⟨size,checks⟩ := attempt_sound A w k cut witness outcome
  refine ⟨?_,checks⟩
  rw [size]
  exact Nat.le_of_lt_succ (List.mem_range.mp finite)

theorem build_none_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) :
    build A w k = none ↔ ¬ HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ) := by
  constructor
  · intro missing valid
    obtain ⟨s,count,cut,mass,certified⟩ :=
      RationalUpperFactorCertificate.exists_sparse_certificate A w k valid
    have finite : s ∈ List.range ((arcSet A).card+2) := by
      rw [List.mem_range,arcSet_value]
      omega
    have casesCut : ∀ i, cut i ∈ candidates A (demands A w) ∅ := by
      obtain ⟨_,checked,_,_,_⟩ := of_decide_eq_true certified
      intro i
      have good := (RationalExactEdgeOracle.checkDemandCut_original_iff A w _).mp (checked i)
      exact (RationalExactEdgeOracle.mem_candidates A (demands A w) _ ∅).mpr
        ⟨good.1,good.2,Finset.disjoint_empty_right _⟩
    have support := supportLists_complete _ _ cut casesCut
    obtain ⟨witness,available⟩ := attempt_complete A w k cut mass certified
    unfold build at missing
    have noneAtSize := List.findSome?_eq_none_iff.mp missing s finite
    have noneAtCut := List.findSome?_eq_none_iff.mp noneAtSize cut support
    rw [available] at noneAtCut
    contradiction
  · intro fails
    cases found : build A w k with
    | none => rfl
    | some witness =>
      exact (fails (RationalUpperFactorCertificate.check_sound A w k witness.cut witness.mass
        ((build_spec A w k found).2))).elim

end DirectedFlowCutGap.RationalUpperFactorBuild
