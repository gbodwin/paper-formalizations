import DirectedFlowCutGap.StateTraceWire
import DirectedFlowCutGap.CachedSnapshots

/-! The two prefix arrays are uniquely determined by the cells. Restore
them after reading a trace and recover the original cached states exactly. -/
namespace DirectedFlowCutGap.CachedStateWire
open BinaryArithmetic (Bits)
open CachedReferenceHeap (Store)
open CachedReferenceExecution (FastState)
open ImmutableReferenceSimulation (Program)
open CachedSnapshots (collect)
variable {C : ℕ}

private theorem arrays {a b : Array ℕ} {n : ℕ} (ha : a.size = n+1) (hb : b.size = n+1)
    (ok : ∀ i ≤ n, a[i]? = b[i]?) : a = b := by
  apply Array.ext (ha.trans hb.symm)
  intro i ia ib
  have e := ok i (by omega)
  rw [Array.getElem?_eq_getElem ia,Array.getElem?_eq_getElem ib] at e
  exact Option.some.inj e

theorem determined {a b : Store} (eq : a.cells.toList = b.cells.toList) : a = b := by
  have same := Array.toList_inj.mp eq
  have sizes := congrArg Array.size same
  have pay : a.cellPrefix = b.cellPrefix := by
    apply arrays a.cell_size (by rw [b.cell_size,sizes])
    intro i hi
    rw [a.cell_spec i hi,b.cell_spec i (by omega),eq]
  have cnt : a.countPrefix = b.countPrefix := by
    apply arrays a.count_size (by rw [b.count_size,sizes])
    intro i hi
    rw [a.count_spec i hi,b.count_spec i (by omega)]
  cases a
  cases b
  simp only at same pay cnt
  subst_vars
  rfl

theorem injective : Function.Injective (@FastState.freeze C) := by
  intro a b h
  cases a
  cases b
  simp only [FastState.freeze,ImmutableReferenceSimulation.State.mk.injEq] at h
  obtain ⟨cells,rfl,rfl,rfl,rfl,rfl⟩ := h
  rw [determined cells]

theorem restore (s : FastState C) : FastState.ofReference s.freeze = s :=
  injective (CachedReferenceExecution.freeze_ofReference _)

def write (states : List (FastState C)) (r : Bits) :=
  StateTraceWire.pack (states.map FastState.freeze) r

def read (C : ℕ) (s : Bits) : Option (List (FastState C) × Bits) := do
  let (states,r) ← StateTraceWire.unpack C s
  return (states.map FastState.ofReference,r)

theorem exact (states : List (FastState C)) (r : Bits) :
    read C (write states r) = some (states,r) := by
  have inv : FastState.ofReference (C:=C) ∘ FastState.freeze = id := funext restore
  simp [read,write,StateTraceWire.correct,List.map_map,inv]

theorem length {p : Program C} {s : FastState C} {h b : ℕ} (n : ℕ) (r : Bits)
    (ok : s.freeze.Bounded h b) :
    (write (collect p n s) r).length ≤ StateTraceWire.allowance C h b n s.source.length + r.length := by
  rw [write,CachedSnapshots.frozen]
  exact StateTraceWire.bounded n r ok

end DirectedFlowCutGap.CachedStateWire
