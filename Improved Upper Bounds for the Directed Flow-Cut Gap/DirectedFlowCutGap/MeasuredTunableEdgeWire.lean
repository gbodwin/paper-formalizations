import DirectedFlowCutGap.RationalTunableEdgeWire
import DirectedFlowCutGap.MeasuredEdgeBudgetLookup

/-! Route both budget queries through the packed comparison ledger and
preserve the cut, failure and unread-tape result of the tunable wire. -/
namespace DirectedFlowCutGap.MeasuredTunableEdgeWire

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeDecomposition (originalTotal)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open RationalTunableEdgeFamily (scale family guardedFamily guardedFamilyUsing guardedFamilyUsing_value)
open MeasuredEdgeBudgetLookup (Entry lookup pack selected)
open RawNonnegativeRational (Code)

abbrev Catalogue := (n : Nat) → Vector Entry (n - 1)

def factors {n : Nat} (table : Vector Entry (n - 1)) (k : Nat) (W : ℚ≥0) : (Nat × Nat) × Nat :=
  let before := lookup table (Code.ofNNRat W)
  let after := lookup table (Code.ofNNRat (scale k * W))
  ((before.1, after.1), before.2 + after.2)

theorem factors_value {n : Nat} (table : Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (k : Nat) (W : ℚ≥0) : (factors (n := n) (pack table) k W).1 =
      (UniversalEdgeBudgetProfile.lookup table W, UniversalEdgeBudgetProfile.lookup table (scale k * W)) := by
  simp only [factors, MeasuredEdgeBudgetLookup.lookup_value, Code.value_ofNNRat]

theorem factors_paid {n b : Nat} (table : Vector Entry (n - 1)) (k : Nat) (W : ℚ≥0)
    (before : (Code.ofNNRat W).Bounded b) (after : (Code.ofNNRat (scale k * W)).Bounded b)
    (entries : ∀ i, (selected table i).fits b) :
    (factors (n := n) table k W).2 ≤ 2 * (1 + (n - 1) * (BinaryRawRational.budget b + 3)) := by
  rw [factors, two_mul]
  exact Nat.add_le_add (MeasuredEdgeBudgetLookup.lookup_paid table _ before entries)
    (MeasuredEdgeBudgetLookup.lookup_paid table _ after entries)

def guardedUsing {n : Nat} (table : Unit → Vector Entry (n - 1)) (k : Nat) (A : Adjacency n) (w : Weights n) :
    Option (RationalWeakFamily.History (Edge n)) × Nat :=
  let W := originalTotal A w
  if 0 < k then
    if W < 1 then (some (family k A w 0), 0)
    else
      let compared := factors (n := n) (table ()) k W
      (if compared.1.2 ≤ 2 * compared.1.1 then some (family k A w compared.1.2) else none, compared.2)
  else (none, 0)

def guarded {n : Nat} (table : Vector Entry (n - 1)) (k : Nat) (A : Adjacency n) (w : Weights n) :
    Option (RationalWeakFamily.History (Edge n)) × Nat :=
  guardedUsing (fun _ => table) k A w

theorem guardedUsing_value {n : Nat} (table : Unit → Vector Entry (n - 1)) (k : Nat)
    (A : Adjacency n) (w : Weights n) : guardedUsing table k A w = guarded (table ()) k A w := rfl

theorem guarded_value {n : Nat} (table : Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (k : Nat) (A : Adjacency n) (w : Weights n) :
    (guarded (pack table) k A w).1 = guardedFamily table k A w := by
  simp only [guarded, guardedUsing, guardedFamily, guardedFamilyUsing, factors_value]
  split
  · split <;> rfl
  · rfl

def draw (catalogue : Catalogue) (k : Nat) (source : Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, Draw n) × Nat :=
  match MeasuredRescaleWire.unpack source with
  | none => (none, 0)
  | some ⟨n, A, w⟩ =>
    if 0 < n then
      let output := guardedUsing (fun _ => catalogue n) k A w
      (output.1.map fun history => ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose history.cuts trials) tape⟩,
        output.2)
    else (none, 0)

theorem draw_value (catalogue : RationalTunableEdgeWire.Catalogue) (k : Nat) (source : Bits) (trials : Nat) (tape : Bits) :
    (draw (fun n => pack (catalogue n)) k source trials tape).1 =
      RationalTunableEdgeWire.draw catalogue k source trials tape := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none => simp [draw, RationalTunableEdgeWire.draw, RationalTunableEdgeWire.prepare, decoded]
  | some data =>
    obtain ⟨n, A, w⟩ := data
    by_cases positive : 0 < n
    · simp [draw, RationalTunableEdgeWire.draw, RationalTunableEdgeWire.prepare, decoded, positive,
        guardedUsing_value, guardedFamilyUsing_value, guarded_value, Option.map_map, Function.comp_def]
    · simp [draw, RationalTunableEdgeWire.draw, RationalTunableEdgeWire.prepare, decoded, positive]

theorem draw_factor_queries_paid {source : Bits} {n k b : Nat} {A : Adjacency n} {w : Weights n}
    (catalogue : Catalogue) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (positive : 0 < n) (before : (Code.ofNNRat (originalTotal A w)).Bounded b)
    (after : (Code.ofNNRat (scale k * originalTotal A w)).Bounded b)
    (entries : ∀ i, (selected (catalogue n) i).fits b) (trials : Nat) (tape : Bits) :
    (draw catalogue k source trials tape).2 ≤ 2 * (1 + (n - 1) * (BinaryRawRational.budget b + 3)) := by
  simp only [draw, decoded, ite_eq_left positive, guardedUsing]
  split
  · split
    · exact Nat.zero_le _
    · exact factors_paid (catalogue n) k (originalTotal A w) before after entries
  · exact Nat.zero_le _

end DirectedFlowCutGap.MeasuredTunableEdgeWire
