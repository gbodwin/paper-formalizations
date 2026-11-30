import DirectedFlowCutGap.BinaryPortLabel
import DirectedFlowCutGap.ClosedBooleanMatrix
import DirectedFlowCutGap.ClosedFlagVector
import DirectedFlowCutGap.BinaryArrayBatch
import DirectedFlowCutGap.BinaryEdgeGadget

/-! Construct the port adjacency and removal mask from retained original
fields. Binary label decoding and the reached fields are charged in place. -/
namespace DirectedFlowCutGap.ClosedPortInputLayout

open Polynomial
open EncodedPortPreparation (Port decodePort portAdj)
open BinaryPortLabel (Bounds)
open EncodedUnitCostReplication (Input)
open RetainedGridState (Flags PairFlags)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childBudget_le childCeiling)

abbrev ArcReader (n : ℕ) := Fin n → Fin n → Bool × ℕ
abbrev FlagReader (n : ℕ) := Fin n → Bool × ℕ

private def arc {n : ℕ} (original : ArcReader n) : Port n → Port n → Bool × ℕ
  | .inl u,.inl v
  | .inr (.inl u),.inl v
  | .inl u,.inr (.inr v) => original u v
  | .inr (.inl u),.inr (.inr v) =>
    let same := BinaryEdgeGadget.equalNatural u.val v.val
    let found := original u v
    (same.1 || found.1,same.2+found.2+6)
  | _,_ => (false,4)

private theorem arc_value {n : ℕ} (D : Input n) (original : ArcReader n)
    (found : ∀ s t : Fin n, (original s t).1=D.adjacency[s.val][t.val]) (u v : Port n) :
    (arc original u v).1=portAdj D u v := by
  have equal (s t : Fin n) : (BinaryEdgeGadget.equalNatural s.val t.val).1=decide (s=t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BinaryEdgeGadget.equalNatural_value,decide_eq_true_eq,Fin.val_inj]
  rcases u with u | u <;> rcases v with v | v
  · simp only [arc,portAdj,found]
  · cases v <;> simp only [arc,portAdj,found]
  · cases u <;> simp only [arc,portAdj,found]
  · cases u <;> cases v <;> simp only [arc,portAdj,found,equal]

private def arcBudget {R : Type*} [Semiring R] (n readCost : R) : R := readCost+64*(n+1)^2+6

private theorem arc_paid {n bound : ℕ} (original : ArcReader n) (paid : ∀ s t, (original s t).2 ≤ bound)
    (u v : Port n) : (arc original u v).2 ≤ arcBudget n bound := by
  have plain (s t : Fin n) : (original s t).2 ≤ arcBudget n bound :=
    (paid s t).trans (by unfold arcBudget; omega)
  have shifted (s t : Fin n) :
      (BinaryEdgeGadget.equalNatural s.val t.val).2+
        (original s t).2+6 ≤ arcBudget n bound := by
    have eq := BinaryEdgeGadget.equalNatural_paid s.isLt.le t.isLt.le
    have read := paid s t
    unfold arcBudget
    omega
  have empty : 4 ≤ arcBudget n bound := by unfold arcBudget; omega
  rcases u with u | u <;> rcases v with v | v
  · exact plain _ _
  · cases v with
    | inl v => exact empty
    | inr v => exact plain _ _
  · cases u with
    | inl u => exact plain _ _
    | inr u => exact empty
  · cases u with
    | inl u => cases v with
      | inl v => exact empty
      | inr v => exact shifted _ _
    | inr u => cases v <;> exact empty

private def cell {n : ℕ} (P : Bounds n) (stored : ArcReader n) (s t : Fin (3*n)) : Bool × ℕ :=
  let u := BinaryPortLabel.decode P s
  let v := BinaryPortLabel.decode P t
  let connected := arc stored u.1 v.1
  (connected.1,u.2+v.2+connected.2+4)

private def cellBudget {R : Type*} [Semiring R] (n readCost : R) : R :=
  2*BinaryPortLabel.decodeBudget n+arcBudget n readCost+4

private theorem cell_paid {n bound : ℕ} (P : Bounds n) (stored : ArcReader n)
    (paid : ∀ s t, (stored s t).2 ≤ bound) (s t : Fin (3*n))
    (first : P.first.length ≤ 3*n) (second : P.second.length ≤ 3*n) :
    (cell P stored s t).2 ≤ cellBudget n bound := by
  have left := BinaryPortLabel.decode_paid P s first second
  have right := BinaryPortLabel.decode_paid P t first second
  have connect := arc_paid stored paid (BinaryPortLabel.decode P s).1 (BinaryPortLabel.decode P t).1
  unfold cellBudget
  change (BinaryPortLabel.decode P s).2+(BinaryPortLabel.decode P t).2+_+4 ≤ _
  omega

private def row {n : ℕ} (P : Bounds n) (stored : ArcReader n) (s : Fin (3*n)) :
    (Vector Bool (3*n) × ℕ) × ℕ :=
  runWithChildWork fun t => let r := cell P stored s t; ((r.1,0),r.2)

private def matrix {n : ℕ} (P : Bounds n) (stored : ArcReader n) : PairFlags (3*n) × ℕ :=
  let rows := runWithChildWork fun s => let r := row P stored s; ((r.1.1,0),r.2)
  (rows.1.1,rows.2)

private def matrixBudget {R : Type*} [Semiring R] (n readCost : R) : R :=
  childCeiling (3*n) 0 (childCeiling (3*n) 0 (cellBudget n readCost))

private theorem matrix_paid {n bound : ℕ} (P : Bounds n) (stored : ArcReader n)
    (readPaid : ∀ s t, (stored s t).2 ≤ bound)
    (first : P.first.length ≤ 3*n) (second : P.second.length ≤ 3*n) :
    (matrix P stored).2 ≤ matrixBudget n bound := by
  have paid (s : Fin (3*n)) : (row P stored s).2 ≤ childCeiling (3*n) 0 (cellBudget n bound) :=
    (runWithChildWork_paid _ (fun _ => le_refl 0) (fun t => cell_paid P stored readPaid s t first second)).trans
      (childBudget_le _ _ _)
  let each (s : Fin (3*n)) : (Vector Bool (3*n) × ℕ) × ℕ :=
    let r := row P stored s
    ((r.1.1,0),r.2)
  exact (runWithChildWork_paid each (fun _ => le_refl 0) paid).trans (childBudget_le _ _ _)

private def removed {n : ℕ} (P : Bounds n) (flags : FlagReader n) (s : Fin (3*n)) : Bool × ℕ :=
  let source := BinaryPortLabel.decode P s
  match source.1 with
  | .inl base =>
    let r := flags base
    (r.1,source.2+r.2+4)
  | .inr _ => (false,source.2+4)

private theorem removed_value {n : ℕ} (P : Bounds n) (low : Flags n) (flags : FlagReader n)
    (found : ∀ i : Fin n, (flags i).1=low[i.val]) (s : Fin (3*n)) :
    (removed P flags s).1 =
      (match decodePort s with | .inl v => low[v.val] | .inr _ => false) := by
  unfold removed
  dsimp only
  rw [BinaryPortLabel.decode_value_eq]
  cases decodePort s <;> simp only [found]

private theorem removed_paid {n bound : ℕ} (P : Bounds n) (flags : FlagReader n)
    (paid : ∀ i, (flags i).2 ≤ bound) (s : Fin (3*n))
    (first : P.first.length ≤ 3*n) (second : P.second.length ≤ 3*n) :
    (removed P flags s).2 ≤ BinaryPortLabel.decodeBudget n+bound+4 := by
  have setup := BinaryPortLabel.decode_paid P s first second
  unfold removed
  dsimp only
  split
  · rename_i u _
    exact Nat.add_le_add_right (Nat.add_le_add setup (paid u)) 4
  · omega

def runWithReaders {n : ℕ} (original : ArcReader n) (flags : FlagReader n) (arcSetup flagSetup : ℕ) :
    EncodedShortcutReachability.Input (3*n) × ℕ :=
  let P := BinaryPortLabel.prepare n
  let adjacency := matrix P.1 original
  let inactive := runWithChildWork fun i => let r := removed P.1 flags i; ((r.1,0),r.2)
  (⟨adjacency.1,inactive.1.1⟩,P.2+arcSetup+flagSetup+adjacency.2+inactive.2+4)

theorem runWithReaders_value {n : ℕ} (D : Input n) (low : Flags n)
    (original : ArcReader n) (flags : FlagReader n) (arcSetup flagSetup : ℕ)
    (arcs : ∀ s t : Fin n, (original s t).1=D.adjacency[s.val][t.val])
    (removedFlags : ∀ s : Fin n, (flags s).1=low[s.val]) :
    (runWithReaders original flags arcSetup flagSetup).1 =
      { adjacency := Vector.ofFn fun s => Vector.ofFn fun t => portAdj D (decodePort s) (decodePort t)
        removed := Vector.ofFn fun s => match decodePort s with
          | .inl v => low[v.val]
          | .inr _ => false } := by
  unfold runWithReaders
  dsimp only
  congr 1
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [matrix,row,runWithChildWork_value,Vector.getElem_ofFn,cell,BinaryPortLabel.decode_value_eq,
      arc_value D original arcs]
  · simp only [runWithChildWork_value,removed_value _ low flags removedFlags]

def budgetWithReaders {R : Type*} [Semiring R] (n arcPack arcRead flagPack flagRead : R) : R :=
  BinaryPortLabel.prepareBudget n+arcPack+flagPack+matrixBudget n arcRead+
    childCeiling (3*n) 0 (BinaryPortLabel.decodeBudget n+flagRead+4)+4

theorem runWithReaders_paid {n arcPack arcRead flagPack flagRead : ℕ} (original : ArcReader n)
    (flags : FlagReader n) {arcSetup flagSetup : ℕ}
    (arcFee : arcSetup ≤ arcPack) (flagFee : flagSetup ≤ flagPack)
    (arcs : ∀ s t, (original s t).2 ≤ arcRead) (removedFlags : ∀ s, (flags s).2 ≤ flagRead) :
    (runWithReaders original flags arcSetup flagSetup).2 ≤ budgetWithReaders n arcPack arcRead flagPack flagRead := by
  let P := BinaryPortLabel.prepare n
  obtain ⟨first,second⟩ := BinaryPortLabel.prepare_fits n
  have adj := matrix_paid P.1 original arcs first second
  let emit (s : Fin (3*n)) : (Bool × ℕ) × ℕ :=
    let flag := removed P.1 flags s
    ((flag.1,0),flag.2)
  let cap := BinaryPortLabel.decodeBudget n+flagRead+4
  have each (s : Fin (3*n)) : (emit s).2 ≤ cap := removed_paid P.1 flags removedFlags s first second
  have removedCost := (runWithChildWork_paid emit (fun _ => le_refl 0) each).trans (childBudget_le _ _ _)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (BinaryPortLabel.prepare_paid n)
      arcFee) flagFee) adj) removedCost) 4

theorem budgetWithReaders_mono {n m a a' r r' f f' s s' : ℕ} (hn : n ≤ m)
    (arcs : a ≤ a') (arcRead : r ≤ r') (flags : f ≤ f') (flagRead : s ≤ s') :
    budgetWithReaders n a r f s ≤ budgetWithReaders m a' r' f' s' := by
  unfold budgetWithReaders matrixBudget cellBudget arcBudget BinaryPortLabel.prepareBudget
    BinaryPortLabel.decodeBudget childCeiling
  dsimp only
  gcongr

theorem budgetWithReaders_eval (n arcPack arcRead flagPack flagRead : Polynomial ℕ) (x : ℕ) :
    (budgetWithReaders n arcPack arcRead flagPack flagRead).eval x=
      budgetWithReaders (n.eval x) (arcPack.eval x) (arcRead.eval x) (flagPack.eval x) (flagRead.eval x) := by
  simp only [budgetWithReaders,matrixBudget,cellBudget,arcBudget,BinaryPortLabel.prepareBudget,
    BinaryPortLabel.decodeBudget,childCeiling,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_zero]

def run {n : ℕ} (D : Input n) (low : Flags n) : EncodedShortcutReachability.Input (3*n) × ℕ :=
  let arcs := ClosedBooleanMatrix.encode D.adjacency
  let flags := ClosedFlagVector.encode low
  runWithReaders (ClosedBooleanMatrix.read arcs.1) (ClosedFlagVector.read flags.1) arcs.2 flags.2

theorem run_value {n : ℕ} (D : Input n) (low : Flags n) :
    (run D low).1 =
      { adjacency := Vector.ofFn fun s => Vector.ofFn fun t => portAdj D (decodePort s) (decodePort t)
        removed := Vector.ofFn fun s => match decodePort s with
          | .inl v => low[v.val]
          | .inr _ => false } :=
  runWithReaders_value D low _ _ _ _ (ClosedBooleanMatrix.read_value D.adjacency) (ClosedFlagVector.read_value low)

theorem portData_value {n : ℕ} (D : Input n) :
    (run D (EncodedPortPreparation.lowMask D)).1=EncodedPortPreparation.portData D :=
  run_value D (EncodedPortPreparation.lowMask D)

def budget {R : Type*} [Semiring R] (n : R) : R :=
  budgetWithReaders n (ClosedBooleanMatrix.encodeBudget n) (ClosedBooleanMatrix.readBudget n)
    (ClosedFlagVector.encodeBudget n) (ClosedFlagVector.readBudget n)

theorem run_paid {n : ℕ} (D : Input n) (low : Flags n) : (run D low).2 ≤ budget n :=
  runWithReaders_paid _ _ (ClosedBooleanMatrix.encode_paid D.adjacency) (ClosedFlagVector.encode_paid low)
    (ClosedBooleanMatrix.read_paid D.adjacency) (ClosedFlagVector.read_paid low)

theorem budget_mono {n m : ℕ} (hn : n ≤ m) : budget n ≤ budget m := by
  apply budgetWithReaders_mono hn
  · unfold ClosedBooleanMatrix.encodeBudget
    gcongr
  · unfold ClosedBooleanMatrix.readBudget
    gcongr
  · unfold ClosedFlagVector.encodeBudget
    gcongr
  · unfold ClosedFlagVector.readBudget
    gcongr

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,budgetWithReaders_eval,ClosedBooleanMatrix.encodeBudget_eval,ClosedBooleanMatrix.readBudget_eval,
    ClosedFlagVector.encodeBudget,ClosedFlagVector.readBudget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

end DirectedFlowCutGap.ClosedPortInputLayout
