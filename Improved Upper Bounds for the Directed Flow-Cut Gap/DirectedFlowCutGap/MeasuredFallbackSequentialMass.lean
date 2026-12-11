import DirectedFlowCutGap.MeasuredFallbackPackedBanks

/-! The fallback scans every matrix entry in row-major order. Traverse the
two banks together so this scan does not repeatedly encode addresses and
restart at the heads of the banks. -/
namespace DirectedFlowCutGap.MeasuredFallbackSequentialMass

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open FallbackMeasuredBankLayout (pack)
open MeasuredFallbackCheckedMass (Result)
open MeasuredFallbackMassBackend (Backend)

private def select (flag : Bool) (weight : Fraction) : Fraction :=
  if flag then weight else zero

private def scanRow : List Bool → List Fraction → List Fraction → List Fraction × Nat
  | flag :: flags, weight :: weights, tail =>
    let rest := scanRow flags weights tail
    (select flag weight :: rest.1,rest.2+6)
  | _, _, tail => (tail,1)

private theorem scanRow_value (flags : List Bool) (weights tail : List Fraction) :
    (scanRow flags weights tail).1 = List.zipWith select flags weights ++ tail := by
  induction flags generalizing weights with
  | nil => rfl
  | cons flag flags ih =>
    cases weights with
    | nil => rfl
    | cons weight weights => simp only [scanRow,ih,List.zipWith_cons_cons,List.cons_append]

private theorem scanRow_paid (flags : List Bool) (weights tail : List Fraction) :
    (scanRow flags weights tail).2 ≤ 6*flags.length+1 := by
  induction flags generalizing weights with
  | nil => rfl
  | cons flag flags ih =>
    cases weights with
    | nil => simp [scanRow]
    | cons weight weights =>
      have fee := ih weights
      simp only [scanRow,List.length_cons]
      omega

private def scanRows : List (List Bool) → List (List Fraction) → List Fraction × Nat
  | row :: rows, values :: weights =>
    let rest := scanRows rows weights
    let current := scanRow row values rest.1
    (current.1,current.2+rest.2+5)
  | _, _ => ([],1)

theorem scanRows_value (flags : List (List Bool)) (weights : List (List Fraction)) :
    (scanRows flags weights).1 = (List.zipWith (List.zipWith select) flags weights).flatten := by
  induction flags generalizing weights with
  | nil => rfl
  | cons row rows ih =>
    cases weights with
    | nil => rfl
    | cons values weights =>
      simp only [scanRows,scanRow_value,ih,List.zipWith_cons_cons,List.flatten_cons]

def scanBudget (rows columns : Nat) : Nat := rows*(6*columns+6)+1

theorem scanRows_paid {columns : Nat} (flags : List (List Bool)) (weights : List (List Fraction))
    (fits : ∀ row ∈ flags, row.length ≤ columns) :
    (scanRows flags weights).2 ≤ scanBudget flags.length columns := by
  induction flags generalizing weights with
  | nil => simp [scanRows,scanBudget]
  | cons row rows ih =>
    cases weights with
    | nil => simp [scanRows,scanBudget]
    | cons values weights =>
      have within := fits row List.mem_cons_self
      have restWithin : ∀ r ∈ rows, r.length ≤ columns :=
        fun r member => fits r (List.mem_cons_of_mem _ member)
      have tailFee := ih weights restWithin
      have rowFee := scanRow_paid row values (scanRows rows weights).1
      simp only [scanRows,scanBudget,List.length_cons,Nat.add_mul,Nat.one_mul] at *
      omega

private def selected {n : Nat} (A : Adjacency n) (w : Weights n) : Weights n :=
  A.zipWith (fun flags values => flags.zipWith select values) w

private theorem selected_banks {n : Nat} (A : Adjacency n) (w : Weights n) :
    List.zipWith (List.zipWith select) (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w) =
      (selected A w).toList.map Vector.toList := by
  simp only [FallbackBitMatrixRead.pack,selected,Vector.toList_zipWith,List.zipWith_map,List.map_zipWith,
    Vector.toList_zipWith]

private theorem selected_order {n : Nat} (A : Adjacency n) (w : Weights n) :
    ((selected A w).toList.map Vector.toList).flatten =
      (RetainedTapeInput.allPairs n).map (MeasuredUnitBudgetPreparation.arcFraction A w) := by
  rw [show ((selected A w).toList.map Vector.toList).flatten = (selected A w).flatten.toList by
    simp only [Vector.flatten,Vector.toList,Array.toList_flatten,Array.toList_map,List.map_map,
      Function.comp_def]
    rfl]
  apply List.ext_getElem
  · simp [RetainedTapeInput.allPairs]
  · intro i left right
    simp only [List.getElem_map, RetainedTapeInput.allPairs, List.getElem_ofFn, Vector.getElem_toList,
      Vector.getElem_flatten, selected, Vector.getElem_zipWith,
      MeasuredUnitBudgetPreparation.arcFraction, select]
    rfl

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let adjacency := pack A
  let weights := pack w
  let scanned := scanRows adjacency.1 weights.1
  let sum := BinaryFractionalRows.sum scanned.1
  ⟨sum.1,sum.2,adjacency.2+weights.2+scanned.2⟩

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    let result := build A w
    (result.mass,result.arithmeticWork) = MeasuredUnitBudgetPreparation.arcMass A w := by
  simp only [build,FallbackMeasuredBankLayout.pack_spec,scanRows_value,selected_banks,selected_order]
  rfl

def budget (n : Nat) : Nat := 2*FallbackMeasuredBankLayout.budget n n+scanBudget n n

theorem build_paid {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).addressWork ≤ budget n := by
  have width (row : List Bool) (member : row ∈ FallbackBitMatrixRead.pack A) : row.length ≤ n := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    simp
  have fee := scanRows_paid (FallbackBitMatrixRead.pack A) (FallbackBitMatrixRead.pack w) width
  simp only [build,FallbackMeasuredBankLayout.pack_spec,budget,two_mul]
  exact Nat.add_le_add_left (by simpa [FallbackBitMatrixRead.pack] using fee) _

theorem budget_mono {n m : Nat} (vertices : n ≤ m) : budget n ≤ budget m := by
  have layout := FallbackMeasuredBankLayout.budget_mono vertices vertices
  unfold budget scanBudget
  gcongr

def backend : Backend :=
  ⟨build,fun n _ => budget n,build_value,fun A w _ => build_paid A w,fun vertices _ => budget_mono vertices⟩

end DirectedFlowCutGap.MeasuredFallbackSequentialMass
