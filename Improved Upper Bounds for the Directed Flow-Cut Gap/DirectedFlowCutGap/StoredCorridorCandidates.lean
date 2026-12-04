import DirectedFlowCutGap.RationalExactEdgeOracle
import DirectedFlowCutGap.MeasuredDirectDemandClosure

namespace DirectedFlowCutGap.StoredCorridorCandidates

open BinaryFractionalWalkOracle (Adjacency graph adjacent)
open RationalExactEdgeOracle (Edge)
open AddressedClosedBooleanMatrix (pack packBudget read readBudget read_value read_paid)
open MeasuredDirectDemandMask (labelEq labelEq_value labelEq_paid comparisonCap)
open EncodedShortcutReachability (Input)
open RetainedTapeInput (allPairs)

variable {n : ℕ}

private def input (A : Adjacency n) : Input n := ⟨A, Vector.replicate n true⟩

private def facts (A : Adjacency n) :=
  let matrix := AddressedShortcutMatrix.runWithAddressedFlags (input A)
  let bank := pack matrix.1 []
  (bank.1, matrix.2 + bank.2)

private theorem read_facts (A : Adjacency n) (s t : Fin n) :
    (read (facts A).1 s t).1 = true ↔ (s,t) ∈ EdgeFactorSearchDomain.reachablePairs A := by
  simp only [facts, read_value, AddressedShortcutMatrix.runWithAddressedFlags_matches]
  let I := input A
  have all : I.removedSet = Finset.univ := by
    ext v
    simp only [I, input, Input.mem_removedSet, Vector.getElem_replicate, Finset.mem_univ]
  have full : ShortcutReachability.restricted I.graph I.removedSet s t = I.graph := by
    ext u v
    simp [ShortcutReachability.restricted, all]
  have same : I.graph = graph A := rfl
  rw [ClosedShortcutMatrix.run_cell, Input.materialize_cell, Input.shortcut_true, full, same,
    EdgeFactorSearchDomain.mem_reachablePairs]

private def canReach (A : Adjacency n) (s t : Fin n) : Bool × ℕ :=
  let same := labelEq s t
  let reached := read (facts A).1 s t
  (same.1 || reached.1, same.2 + reached.2 + 2)

private theorem canReach_value (A : Adjacency n) (s t : Fin n) :
    (canReach A s t).1 =
      decide (s = t ∨ (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset) := by
  apply Bool.eq_iff_iff.mpr
  simp only [canReach, Bool.or_eq_true, labelEq_value, decide_eq_true_eq, read_facts, List.mem_toFinset]

private def admitted (readPath : Fin n → Fin n → Bool × ℕ) (edge : Edge n) :
    List (Edge n) → Bool × ℕ
  | [] => (false, 1)
  | (s,t)::rest =>
    let left := readPath s edge.1
    let right := readPath edge.2 t
    if left.1 && right.1 then (true, left.2 + right.2 + 4)
    else
      let remaining := admitted readPath edge rest
      (remaining.1, left.2 + right.2 + remaining.2 + 4)

private theorem admitted_value (readPath : Fin n → Fin n → Bool × ℕ) (edge : Edge n) (D : List (Edge n)) :
    (admitted readPath edge D).1 =
      D.any (fun (s,t) => (readPath s edge.1).1 && (readPath edge.2 t).1) := by
  induction D with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨s,t⟩ := first
    simp only [admitted, List.any_cons]
    split <;> simp_all

private theorem admitted_work_le (readPath : Fin n → Fin n → Bool × ℕ) (edge : Edge n)
    (D : List (Edge n)) (fee : ℕ) (fit : ∀ s t, (readPath s t).2 ≤ fee) :
    (admitted readPath edge D).2 ≤ D.length * (2*fee+4) + 1 := by
  induction D with
  | nil => simp [admitted]
  | cons first rest ih =>
    obtain ⟨s,t⟩ := first
    have left := fit s edge.1
    have right := fit edge.2 t
    simp only [admitted, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

private def select (eligible : Edge n → Bool × ℕ) : List (Edge n) → List (Edge n) × ℕ
  | [] => ([], 1)
  | e::rest =>
    let observed := eligible e
    let tail := select eligible rest
    (if observed.1 then e :: tail.1 else tail.1, observed.2 + tail.2 + 4)

private theorem select_value (eligible : Edge n → Bool × ℕ) (arcs : List (Edge n)) :
    (select eligible arcs).1 = arcs.filter (fun e => (eligible e).1) := by
  induction arcs with
  | nil => rfl
  | cons e rest ih => simp only [select, List.filter_cons, ih]

private theorem select_work_le (eligible : Edge n → Bool × ℕ) (arcs : List (Edge n)) (fee : ℕ)
    (fit : ∀ e, (eligible e).2 ≤ fee) :
    (select eligible arcs).2 ≤ arcs.length * (fee+4) + 1 := by
  induction arcs with
  | nil => simp [select]
  | cons e rest ih =>
    have current := fit e
    simp only [select, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def eligible (A : Adjacency n) (D : List (Edge n)) (allowed : Edge n → Bool × ℕ)
    (readPath : Fin n → Fin n → Bool × ℕ) (e : Edge n) : Bool × ℕ :=
  let actual := adjacent A e.1 e.2
  let permission := allowed e
  if actual.1 && permission.1 then
    let covered := admitted readPath e D
    (covered.1, actual.2 + permission.2 + covered.2 + 4)
  else (false, actual.2 + permission.2 + 4)

private def buildWith (A : Adjacency n) (D : List (Edge n)) (allowed : Edge n → Bool × ℕ) :
    List (Edge n) × ℕ :=
  let reached := facts A
  let readPath := fun s t =>
    let same := labelEq s t
    let connected := read reached.1 s t
    (same.1 || connected.1, same.2 + connected.2 + 2)
  let result := select (eligible A D allowed readPath) (allPairs n)
  (result.1, reached.2 + result.2 + 2)

private def setPermission (avoid : Finset (Edge n)) (e : Edge n) : Bool × ℕ :=
  (decide (e ∉ avoid), 0)

def build (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    List (Edge n) × ℕ :=
  buildWith A D (setPermission avoid)

private theorem buildWith_value (A : Adjacency n) (D : List (Edge n)) (allowed : Edge n → Bool × ℕ)
    (avoid : Finset (Edge n)) (value : ∀ e, (allowed e).1 = decide (e ∉ avoid)) :
    (buildWith A D allowed).1 = RationalExactEdgeOracle.allowedCorridorArcs A D avoid := by
  simp only [buildWith, select_value]
  change (allPairs n).filter (fun e => (eligible A D allowed (canReach A) e).1) =
    (((allPairs n).filter fun e => A[e.1.val][e.2.val]).filter fun e => e ∉ avoid).filter
      (fun e => decide (e ∈ RationalDemandPathCorridor.corridor A D))
  simp only [List.filter_filter]
  apply congrArg (fun predicate => (allPairs n).filter predicate)
  funext e
  simp only [eligible, value, adjacent, EncodedArrayStorage.readCallback,
    RationalDemandPathCorridor.corridor, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [admitted_value]
  apply Bool.eq_iff_iff.mpr
  by_cases hA : A[e.1.val][e.2.val] = true <;> by_cases hE : e ∈ avoid <;>
    simp [hA, hE, canReach_value]
  change (∃ a b, (a,b) ∈ D ∧
      (a = e.1 ∨ (a,e.1) ∈ EdgeFactorSearchDomain.reachablePairs A) ∧
      (e.2 = b ∨ (e.2,b) ∈ EdgeFactorSearchDomain.reachablePairs A)) ↔
    ∃ a b, (a,b) ∈ D ∧
      decide (a = e.1 ∨ (a,e.1) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset) = true ∧
      decide (e.2 = b ∨ (e.2,b) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset) = true
  simp only [decide_eq_true_eq, List.mem_toFinset]

private def budgetWith (n demands allowance : ℕ) : ℕ :=
  let query := comparisonCap n + readBudget n + 2
  AddressedShortcutMatrix.addressedFlagsBudget n + packBudget n +
    (n*n*(demands*(2*query+4)+(allowance+32))+1) + 2

private theorem buildWith_paid (A : Adjacency n) (D : List (Edge n)) (allowed : Edge n → Bool × ℕ)
    (allowance : ℕ) (permissionPaid : ∀ e, (allowed e).2 ≤ allowance) :
    (buildWith A D allowed).2 ≤ budgetWith n D.length allowance := by
  let query := comparisonCap n + readBudget n + 2
  have reads (s t : Fin n) : (canReach A s t).2 ≤ query :=
    Nat.add_le_add_right (Nat.add_le_add (labelEq_paid s t) (read_paid _ [] s t)) 2
  have eligiblePaid (e : Edge n) :
      (eligible A D allowed (canReach A) e).2 ≤ D.length*(2*query+4)+(allowance+28) := by
    have permission := permissionPaid e
    have covered := admitted_work_le (canReach A) e D query reads
    simp only [eligible, adjacent, EncodedArrayStorage.readCallback]
    by_cases handled : (A[e.1.val][e.2.val] && (allowed e).1) = true
    · simp only [handled, ite_true]
      omega
    · simp only [handled, Bool.false_eq_true, ite_false]
      omega
  have pairs : (allPairs n).length = n*n := by
    simp [allPairs]
  have scan := select_work_le (eligible A D allowed (canReach A)) (allPairs n)
    (D.length*(2*query+4)+(allowance+28)) eligiblePaid
  rw [pairs] at scan
  have prepared : (facts A).2 ≤ AddressedShortcutMatrix.addressedFlagsBudget n + packBudget n :=
    Nat.add_le_add (AddressedShortcutMatrix.runWithAddressedFlags_paid _) (AddressedClosedBooleanMatrix.pack_paid _ [])
  change (facts A).2 + (select (eligible A D allowed (canReach A)) (allPairs n)).2 + 2 ≤ _
  have scanBound : (select (eligible A D allowed (canReach A)) (allPairs n)).2 ≤
      n*n*(D.length*(2*query+4)+(allowance+32))+1 := by
    have regroup : allowance + 28 + 4 = allowance + 32 := by omega
    rw [Nat.add_assoc (D.length*(2*query+4)), regroup] at scan
    exact scan
  exact Nat.add_le_add_right (Nat.add_le_add prepared scanBound) 2


theorem build_value (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (build A D avoid).1 = RationalExactEdgeOracle.allowedCorridorArcs A D avoid :=
  buildWith_value A D (setPermission avoid) avoid (fun _ => rfl)

def budget (n demands : ℕ) : ℕ := budgetWith n demands 0

theorem build_paid (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (build A D avoid).2 ≤ budget n D.length :=
  buildWith_paid A D (setPermission avoid) 0 (fun _ => le_rfl)

private def reverseAcc : List (Edge n) → List (Edge n) → List (Edge n) × ℕ
  | [], reversed => (reversed, 1)
  | edge::rest, reversed =>
    let next := reverseAcc rest (edge::reversed)
    (next.1, next.2 + 1)

private theorem reverseAcc_value (arcs reversed : List (Edge n)) :
    (reverseAcc arcs reversed).1 = arcs.reverse ++ reversed := by
  induction arcs generalizing reversed with
  | nil => rfl
  | cons edge rest ih => simp [reverseAcc, ih, List.reverse_cons, List.append_assoc]

private theorem reverseAcc_work (arcs reversed : List (Edge n)) :
    (reverseAcc arcs reversed).2 = arcs.length + 1 := by
  induction arcs generalizing reversed with
  | nil => rfl
  | cons edge rest ih => simp [reverseAcc, ih]

private theorem buildWith_length_le (A : Adjacency n) (D : List (Edge n)) (allowed : Edge n → Bool × ℕ) :
    (buildWith A D allowed).1.length ≤ n*n := by
  simp only [buildWith, select_value]
  exact (List.length_filter_le _ _).trans_eq (by simp [allPairs])

/-- Share the exact search order and charge each list step of its reversal. -/
def buildReversed (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    List (Edge n) × ℕ :=
  let selected := build A D avoid
  let reversed := reverseAcc selected.1 []
  (reversed.1, selected.2 + reversed.2)

theorem buildReversed_value (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (buildReversed A D avoid).1 = (RationalExactEdgeOracle.allowedCorridorArcs A D avoid).reverse := by
  simp only [buildReversed, reverseAcc_value, List.append_nil, build_value]

def reversedBudget (n demands : ℕ) : ℕ := budget n demands + (n*n+1)

theorem buildReversed_paid (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (buildReversed A D avoid).2 ≤ reversedBudget n D.length := by
  simp only [buildReversed, reverseAcc_work, reversedBudget]
  exact Nat.add_le_add (build_paid A D avoid) (Nat.add_le_add_right (buildWith_length_le A D (setPermission avoid)) 1)

private def maskPermission (forbidden : Adjacency n) (edge : Edge n) : Bool × ℕ :=
  let observed := adjacent forbidden edge.1 edge.2
  (!observed.1, observed.2)

/-- Use addressed forbidden-arc flags and charge each read in the shared corridor scan. -/
def buildReversedMasked (A : Adjacency n) (D : List (Edge n)) (forbidden : Adjacency n) :
    List (Edge n) × ℕ :=
  let selected := buildWith A D (maskPermission forbidden)
  let reversed := reverseAcc selected.1 []
  (reversed.1, selected.2 + reversed.2)

theorem buildReversedMasked_value (A : Adjacency n) (D : List (Edge n))
    (forbidden : Adjacency n) (avoid : Finset (Edge n))
    (flags : ∀ s t : Fin n, forbidden[s.val][t.val] = decide ((s,t) ∈ avoid)) :
    (buildReversedMasked A D forbidden).1 = (RationalExactEdgeOracle.allowedCorridorArcs A D avoid).reverse := by
  have permission (e : Edge n) : (maskPermission forbidden e).1 = decide (e ∉ avoid) := by
    obtain ⟨s,t⟩ := e
    simp [maskPermission, adjacent, EncodedArrayStorage.readCallback, flags]
  simp only [buildReversedMasked, reverseAcc_value, List.append_nil,
    buildWith_value A D (maskPermission forbidden) avoid permission]

def maskedReversedBudget (n demands : ℕ) : ℕ :=
  budgetWith n demands 18 + (n*n+1)

theorem buildReversedMasked_paid (A : Adjacency n) (D : List (Edge n)) (forbidden : Adjacency n) :
    (buildReversedMasked A D forbidden).2 ≤ maskedReversedBudget n D.length := by
  have payment (edge : Edge n) : (maskPermission forbidden edge).2 ≤ 18 := by
    simp [maskPermission, adjacent, EncodedArrayStorage.readCallback]
  simp only [buildReversedMasked, reverseAcc_work, maskedReversedBudget]
  exact Nat.add_le_add (buildWith_paid A D (maskPermission forbidden) 18 payment)
    (Nat.add_le_add_right (buildWith_length_le A D (maskPermission forbidden)) 1)

end DirectedFlowCutGap.StoredCorridorCandidates
