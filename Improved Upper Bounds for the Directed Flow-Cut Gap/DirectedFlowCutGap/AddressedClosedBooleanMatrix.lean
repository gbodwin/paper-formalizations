import DirectedFlowCutGap.AddressedFlagVector
import DirectedFlowCutGap.RetainedGridState

/-! Read a square Boolean table at row-major binary addresses. -/
namespace DirectedFlowCutGap.AddressedClosedBooleanMatrix

open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation (BitState)
open RetainedGridState (PairFlags)
open AddressedExecutionReadback (Result)

private def flatten {m : ℕ} (table : PairFlags m) : Vector Bool (m*m) :=
  Vector.ofFn fun i =>
    let (s,t) := finProdFinEquiv.symm i
    table[s.val][t.val]

private theorem flatten_at {m : ℕ} (table : PairFlags m) (s t : Fin m) :
    (flatten table)[(finProdFinEquiv (s,t)).val]=table[s.val][t.val] := by
  simp only [flatten,Vector.getElem_ofFn]
  let p : Fin m × Fin m := (s,t)
  let q := finProdFinEquiv.symm (finProdFinEquiv p)
  change table[q.1.val][q.2.val] = _
  exact congrArg (fun v : Fin m × Fin m => table[v.1.val][v.2.val])
    (finProdFinEquiv.symm_apply_apply p)

def pack {m : ℕ} (table : PairFlags m) (source : Bits) : BitState 1 × ℕ :=
  AddressedFlagVector.pack (flatten table) source

def lookup {m : ℕ} (stored : BitState 1) (s t : Fin m) : Option (Result 1) :=
  AddressedFlagVector.lookup stored (finProdFinEquiv (s,t))

def read {m : ℕ} (stored : BitState 1) (s t : Fin m) : Bool × ℕ :=
  AddressedFlagVector.read stored (finProdFinEquiv (s,t))

def packRetained {m : ℕ} (table : PairFlags m) (source : Bits) : CachedReferenceExecution.FastState 1 × ℕ :=
  AddressedFlagVector.packRetained (flatten table) source

def readRetained {m : ℕ} (stored : CachedReferenceExecution.FastState 1) (s t : Fin m) : Bool × ℕ :=
  AddressedFlagVector.readRetained stored (finProdFinEquiv (s,t))

theorem packRetained_fee {m : ℕ} (table : PairFlags m) (source : Bits) :
    (packRetained table source).2=(pack table source).2 := rfl

theorem readRetained_pack {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    readRetained (packRetained table source).1 s t=read (pack table source).1 s t :=
  AddressedFlagVector.readRetained_pack (flatten table) source (finProdFinEquiv (s,t))

def packBudget {R : Type*} [Semiring R] (m : R) : R := AddressedFlagVector.packBudget (m*m)

def readBudget {R : Type*} [Semiring R] (m : R) : R := AddressedFlagVector.readBudget (m*m)

theorem pack_paid {m : ℕ} (table : PairFlags m) (source : Bits) :
    (pack table source).2 ≤ packBudget m :=
  AddressedFlagVector.pack_paid (flatten table) source

theorem lookup_spec {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    ∃ result extra, lookup (pack table source).1 s t=some result ∧
      result.payload=some [table[s.val][t.val]] ∧
      result.state.heap=(pack table source).1.heap++extra ∧
      result.state.source=source ∧ result.operations+4 ≤ readBudget m := by
  simpa only [lookup,pack,readBudget,flatten_at] using
    AddressedFlagVector.lookup_spec (flatten table) source (finProdFinEquiv (s,t))

theorem read_value {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    (read (pack table source).1 s t).1=table[s.val][t.val] :=
  (AddressedFlagVector.read_value (flatten table) source (finProdFinEquiv (s,t))).trans (flatten_at table s t)

theorem read_paid {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    (read (pack table source).1 s t).2 ≤ readBudget m :=
  AddressedFlagVector.read_paid (flatten table) source (finProdFinEquiv (s,t))

theorem packBudget_mono {m n : ℕ} (fit : m ≤ n) : packBudget m ≤ packBudget n :=
  AddressedFlagVector.packBudget_mono (Nat.mul_le_mul fit fit)

theorem readBudget_mono {m n : ℕ} (fit : m ≤ n) : readBudget m ≤ readBudget n :=
  AddressedFlagVector.readBudget_mono (Nat.mul_le_mul fit fit)

theorem packBudget_eval (m : Polynomial ℕ) (x : ℕ) : (packBudget m).eval x=packBudget (m.eval x) := by
  simp only [packBudget,AddressedFlagVector.packBudget_eval,Polynomial.eval_mul]

theorem readBudget_eval (m : Polynomial ℕ) (x : ℕ) : (readBudget m).eval x=readBudget (m.eval x) := by
  simp only [readBudget,AddressedFlagVector.readBudget_eval,Polynomial.eval_mul]

end DirectedFlowCutGap.AddressedClosedBooleanMatrix
