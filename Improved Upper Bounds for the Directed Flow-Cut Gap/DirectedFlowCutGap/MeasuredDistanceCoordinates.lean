import DirectedFlowCutGap.MeasuredClippedCoordinate
import DirectedFlowCutGap.CachedDistanceTable
import DirectedFlowCutGap.MeasuredPotentialPeriod

/-! A retained table can provide both the reachable-threshold flags and the
clipped integer coordinates without normalizing any intermediate rational. -/
namespace DirectedFlowCutGap.MeasuredDistanceCoordinates

open scoped BigOperators NNRat ENNReal
open BinaryArithmetic (Bits value lessEqual lessEqual_spec)
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalSparsestEdgeDistances (distance)
open MeasuredClippedCoordinate (clipped coordinate)

abbrev Entry := Bool × Nat

private def cell (period : Bits) (input : Option Fraction) : Entry × Nat :=
  let scaled := coordinate period input
  match input with
  | none => ((false,scaled.1),scaled.2+4)
  | some q =>
    let reached := lessEqual q.den q.num
    ((reached.1,scaled.1),scaled.2+reached.2+4)

private theorem cell_value (period : Bits) (input : Option Fraction) :
    let d := input.map (fun q => (BinaryRational.decode q).value)
    (cell period input).1 =
      (decide (∃ r ∈ d, 1 ≤ r), ⌊(value period : ℚ≥0)*clipped d⌋₊) := by
  intro d
  apply Prod.ext
  · cases input with
    | none => simp [cell,d]
    | some q =>
      apply Bool.eq_iff_iff.mpr
      have den : 0 < (value q.den : ℚ≥0) := by exact_mod_cast q.den_pos
      simp only [cell,d,Option.map_some,Option.mem_some_iff,decide_eq_true_eq,lessEqual_spec]
      have atLeast : (∃ r, (BinaryRational.decode q).value = r ∧ 1 ≤ r) ↔
          1 ≤ (BinaryRational.decode q).value := by
        constructor
        · rintro ⟨_,rfl,far⟩
          exact far
        · intro far
          exact ⟨_,rfl,far⟩
      rw [atLeast]
      change value q.den ≤ value q.num ↔ 1 ≤ (value q.num : ℚ≥0)/value q.den
      rw [le_div_iff₀ den,one_mul]
      exact_mod_cast (Iff.rfl : value q.den ≤ value q.num ↔ value q.den ≤ value q.num)
  · cases input with
    | none => exact MeasuredClippedCoordinate.coordinate_value period none
    | some q => exact MeasuredClippedCoordinate.coordinate_value period (some q)

private def cellWork (width : Nat) : Nat :=
  MeasuredClippedCoordinate.budget width+17*(width+1)+4

private theorem cell_paid {period : Bits} {input : Option Fraction} {width : Nat}
    (periodFit : period.length ≤ width)
    (fits : ∀ q, input = some q → period.length+max q.num.length q.den.length ≤ width) :
    (cell period input).2 ≤ cellWork width := by
  have scaled := MeasuredClippedCoordinate.coordinate_paid periodFit fits
  cases input with
  | none => simp only [cell,cellWork]; omega
  | some q =>
    have combined := fits q rfl
    have maxFit : max q.den.length q.num.length ≤ width := by
      rw [max_comm]
      omega
    have compare := (lessEqual_spec q.den q.num).2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right maxFit 1))
    simp only [cell,cellWork]
    omega

/-- Each output stores reachability at threshold one, together with the
coordinate obtained by scaling the clipped distance by the given period. -/
def build {n : Nat} (A : Adjacency n) (w : Weights n) (period : Bits) :
    Vector (Vector Entry n) n × Nat :=
  let cached := CachedDistanceTable.binaryTable A w
  let rows := Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
    cell period ((cached.1.get t).get s)
  (rows.map fun row => row.map Prod.fst, cached.2+(∑ s : Fin n, ∑ t : Fin n, ((rows.get s).get t).2)+n*n+n+1)

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) (period : Bits) (s t : Fin n) :
    ((build A w period).1.get s).get t =
      (decide (∃ r ∈ distance A w (s,t), 1 ≤ r),
        ⌊(value period : ℚ≥0)*clipped (distance A w (s,t))⌋₊) := by
  simp only [build,Vector.get_map,Vector.get_ofFn,cell_value,CachedDistanceTable.binaryTable_value]

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (period : Bits)
    (bounded : ∀ a b : Fin n, StoredBounded ((w.get a).get b) width) :
    (build A w period).2 ≤ n*CachedDistanceTable.columnWork n width+n+1+
      n*n*cellWork (period.length+n*(width+2)+1)+n*n+n+1 := by
  let limit := n*(width+2)+1
  let cap := period.length+limit
  have each (s t : Fin n) :
      (cell period (((CachedDistanceTable.binaryTable A w).1.get t).get s)).2 ≤ cellWork cap := by
    apply cell_paid (Nat.le_add_right _ _)
    intro q h
    have fromColumn : (CachedDistanceTable.binaryColumn A w t).1.get s = some q := by
      simpa only [CachedDistanceTable.binaryTable,Vector.get_map,Vector.get_ofFn] using h
    obtain ⟨num,den⟩ := CachedDistanceTable.binaryColumn_stored A w s t bounded fromColumn
    exact Nat.add_le_add_left (max_le num den) _
  have rows : (∑ s : Fin n, ∑ t : Fin n, (cell period (((CachedDistanceTable.binaryTable A w).1.get t).get s)).2) ≤
      n*n*cellWork cap := by
    calc
      _ ≤ ∑ _s : Fin n, ∑ _t : Fin n, cellWork cap :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => each s t))
      _ = _ := by simp [Nat.mul_assoc]
  simp only [build,Vector.get_ofFn]
  simpa only [cap,limit,Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (CachedDistanceTable.binaryTable_paid A w bounded) rows) (n*n)) n) 1

abbrev Output (n : Nat) := Adjacency n × Nat × Vector (Vector Entry n) n

/-- Use the checked original graph-only wire and its common period. -/
def prepare (source : Bits) : Option (Σ n, Output n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,A,w⟩ =>
    let period := MeasuredPotentialPeriod.evaluate w
    let natural := BinaryNaturalView.decode period.1
    let table := build A w period.1
    (some ⟨n,(A,natural.1,table.1)⟩,parsed.2+period.2+natural.2+table.2+12)

theorem prepare_reached (source : Bits) :
    (prepare source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      let period := MeasuredPotentialPeriod.evaluate w
      ⟨n,(A,(BinaryNaturalView.decode period.1).1,(build A w period.1).1)⟩ := by
  unfold prepare
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    rfl

theorem prepare_value (source : Bits) :
    (prepare source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      let H := RationalComputedPotential.period w
      ⟨n,(A,H, Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
        (decide (∃ r ∈ distance A w (s,t), 1 ≤ r), ⌊(H : ℚ≥0)*clipped (distance A w (s,t))⌋₊))⟩ := by
  unfold prepare
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    change some (⟨n,(A,(BinaryNaturalView.decode (MeasuredPotentialPeriod.evaluate w).1).1,
      (build A w (MeasuredPotentialPeriod.evaluate w).1).1)⟩ : Σ k, Output k) =
      some ⟨n,(A,RationalComputedPotential.period w,
        Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
          (decide (∃ r ∈ distance A w (s,t), 1 ≤ r),
            ⌊(RationalComputedPotential.period w : ℚ≥0)*clipped (distance A w (s,t))⌋₊))⟩
    apply congrArg some
    apply congrArg (Sigma.mk n)
    apply congrArg (Prod.mk A)
    apply Prod.ext
    · rw [BinaryNaturalView.decode_value,MeasuredPotentialPeriod.evaluate_value]
    · apply Vector.ext
      intro s hs
      apply Vector.ext
      intro t ht
      simpa only [Vector.getElem_ofFn,Vector.get_eq_getElem,MeasuredPotentialPeriod.evaluate_value] using
        build_value A w (MeasuredPotentialPeriod.evaluate w).1 ⟨s,hs⟩ ⟨t,ht⟩

private def buildBudget (n width periodWidth : Nat) : Nat :=
  n*CachedDistanceTable.columnWork n width+n+1+
    n*n*cellWork (periodWidth+n*(width+2)+1)+n*n+n+1

private theorem buildBudget_mono {n limit width period largePeriod : Nat}
    (vertices : n ≤ limit) (periodFit : period ≤ largePeriod) :
    buildBudget n width period ≤ buildBudget limit width largePeriod := by
  unfold buildBudget CachedDistanceTable.columnWork BinaryFractionalWalkBounds.roundsBound
    BinaryFractionalWalkBounds.passBound BinaryFractionalWalkBounds.relaxBound
    cellWork MeasuredClippedCoordinate.budget
  gcongr

private theorem unpack_mono {n m width : Nat} (fits : n ≤ m) :
    MeasuredRescaleWire.unpackBudget n width ≤ MeasuredRescaleWire.unpackBudget m width := by
  change ChargedSourceAssembly.parseBudget width+(20*n*n+12*n+8)+5 ≤
    ChargedSourceAssembly.parseBudget width+(20*m*m+12*m+8)+5
  gcongr

def prepareBudget (bits : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget bits bits+(bits^2+1)*(512*(bits^3+2)^2+4)+
    16*(bits^3+2)^2+buildBudget bits bits (bits^3+1)+12

theorem prepare_paid (source : Bits) : (prepare source).2 ≤ prepareBudget source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  unfold prepare
  dsimp only
  cases scanned : (MeasuredRescaleWire.unpackPaid source).1 with
  | none =>
    simp only [scanned,Option.map_none,Option.getD_none] at parser
    have cost := parser.trans (unpack_mono (n:=0) (m:=source.length) (Nat.zero_le _))
    change (MeasuredRescaleWire.unpackPaid source).2+4 ≤ _
    unfold prepareBudget
    omega
  | some found =>
    obtain ⟨n,A,w⟩ := found
    have parsed := (MeasuredRescaleWire.unpackPaid_value source).symm.trans scanned
    obtain ⟨vertices,width⟩ := MeasuredRescaleWire.unpack_fields parsed
    have cost : (MeasuredRescaleWire.unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget source.length source.length := by
      simpa only [scanned,Option.map_some,Option.getD_some] using
        parser.trans (by rw [scanned,Option.map_some,Option.getD_some]; exact unpack_mono vertices)
    have period := MeasuredPotentialPeriod.evaluate_paid parsed
    have periodFit := MeasuredPotentialPeriod.evaluate_width parsed
    have decode : (BinaryNaturalView.decode (MeasuredPotentialPeriod.evaluate w).1).2 ≤
        16*(source.length^3+2)^2 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (BinaryNaturalView.decode_paid (MeasuredPotentialPeriod.evaluate w).1).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right periodFit 1) 2))
    have cells : (build A w (MeasuredPotentialPeriod.evaluate w).1).2 ≤
        buildBudget source.length source.length (source.length^3+1) := by
      exact (build_paid A w _ width).trans (buildBudget_mono vertices periodFit)
    change (MeasuredRescaleWire.unpackPaid source).2+(MeasuredPotentialPeriod.evaluate w).2+
      (BinaryNaturalView.decode (MeasuredPotentialPeriod.evaluate w).1).2+
      (build A w (MeasuredPotentialPeriod.evaluate w).1).2+12 ≤ _
    unfold prepareBudget
    omega

end DirectedFlowCutGap.MeasuredDistanceCoordinates
