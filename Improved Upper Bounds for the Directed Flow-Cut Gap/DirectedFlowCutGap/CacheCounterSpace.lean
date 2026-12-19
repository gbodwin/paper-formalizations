import DirectedFlowCutGap.CachedSnapshots
import DirectedFlowCutGap.CachedHeapWidths

/-! Count both prefix arrays, with each entry in binary and one delimiter.
The arrays begin at index zero and include the terminal prefix. -/
namespace DirectedFlowCutGap.CacheCounterSpace
open ImmutableReferenceSimulation
open CachedReferenceHeap (Store)
open CachedReferenceExecution (FastState)
open CachedSnapshots (collect footprint)
open CachedHeapWidths (payload_counter address_counter)

def entry (a : Array ℕ) (i : ℕ) := (a[i]?.getD 0).size+1

def table (a : Array ℕ) := ((List.range a.size).map (entry a)).sum

def metadata (s : Store) := table s.cellPrefix + table s.countPrefix

def cap {R : Type*} [Semiring R] (h b : R) :=
  (h+1)*(h*(8*(b+1))+1)+(h+1)*(42*h*(h+1)+1)

private theorem width (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem total (a : Array ℕ) (m : ℕ) (ok : ∀ i < a.size, a[i]?.getD 0 ≤ m) :
    table a ≤ a.size*(m+1) := by
  have aux (l : List ℕ) (inside : ∀ i ∈ l, i < a.size) :
      (l.map (entry a)).sum ≤ l.length*(m+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have one : entry a i ≤ m+1 := Nat.add_le_add_right
        ((width _).trans (ok i (inside i (by simp)))) 1
      have tail := ih (fun j hj => inside j (by simp [hj]))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  simpa only [table,List.length_range] using aux (List.range a.size) (fun _ hi => List.mem_range.mp hi)

theorem counters (s : Store) {h b : ℕ} (fit : Heap.Bounded b s.cells.toList)
    (num : s.cells.size ≤ h) : metadata s ≤ cap h b := by
  have a := total s.cellPrefix (h*(8*(b+1))) (fun i hi => by
    rw [s.cell_size] at hi
    exact (payload_counter s b i fit (by omega)).trans (Nat.mul_le_mul_right _ (by omega)))
  have c := total s.countPrefix (42*h*(h+1)) (fun i hi => by
    rw [s.count_size] at hi
    apply (address_counter s i (by omega)).trans
    have small := width i
    gcongr <;> omega)
  rw [s.cell_size] at a
  rw [s.count_size] at c
  exact Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right num 1)))
    (c.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right num 1)))

variable {C : ℕ}

def space (s : FastState C) := footprint s + metadata s.store

def limit {R : Type*} [Semiring R] (c h b : R) :=
  MachineSnapshots.allowance c h b + cap h b

theorem one {s : FastState C} {h b : ℕ} (ok : s.freeze.Bounded h b) :
    space s ≤ limit C h b := by
  have count := ok.1
  simp only [State.records,FastState.freeze,Array.length_toList] at count
  exact Nat.add_le_add (MachineSnapshots.one ok) (counters s.store ok.2.2.1 (by omega))

def bound {R : Type*} [Semiring R] (c h b n : R) := (n+1)*limit c (h+n) (b+n)

theorem sequence {p : Program C} {s : FastState C} {h b : ℕ} (n : ℕ)
    (ok : s.freeze.Bounded h b) :
    ((collect p n s).map space).sum ≤ bound C h b n := by
  induction n generalizing s h b with
  | zero => simpa [collect,bound] using one ok
  | succ n ih =>
    have head := one (s:=s) (ok.mono (Nat.le_add_right h (n+1)) (Nat.le_add_right b (n+1)))
    rw [collect,CachedBinaryAttempt.value_eq]
    cases e : CachedReferenceExecution.attempt p s with
    | stopped =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,bound,
        Nat.add_mul,Nat.one_mul]
      omega
    | completed r =>
      have t : tick p s.freeze = some r.freeze := by
        rw [← ImmutableReferenceTerminal.attempt_result,← CachedReferenceExecution.attempt_eq,e]
        rfl
      have rest := ih (s:=r.state) (tick_controlled ok t).1
      unfold bound at rest
      rw [show h+1+n=h+(n+1) by omega, show b+1+n=b+(n+1) by omega] at rest
      simp only [List.map_cons,List.sum_cons,bound,Nat.add_mul,Nat.one_mul] at *
      omega

end DirectedFlowCutGap.CacheCounterSpace
