import DirectedFlowCutGap.AddressedVectorSetup
import DirectedFlowCutGap.MeasuredSurvivorMatrix

/-! Store the original Boolean adjacency in the addressed heap. Read both
coordinates of the induced matrix in the reached order, allowing repeated
labels for cost replicas. -/
namespace DirectedFlowCutGap.AddressedSurvivorMatrix

open BinaryArithmetic (Bits)
open RetainedGridState (PairFlags)

private def words {m : ℕ} (D : PairFlags m) : Vector Bits (m*m) :=
  Vector.ofFn fun i =>
    let p : Fin m × Fin m := finProdFinEquiv.symm i
    [D[p.1.val][p.2.val]]

private def projected {m k : ℕ} (labels : Vector (Fin m) k) (i : Fin (k*k)) : Fin m × Fin m :=
  let p : Fin k × Fin k := finProdFinEquiv.symm i
  (labels[p.1.val],labels[p.2.val])

private def indices {m k : ℕ} (labels : Vector (Fin m) k) : List (Fin (m*m)) :=
  (List.finRange (k*k)).map fun i => finProdFinEquiv (projected labels i)

private def returned {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) : List Bits :=
  (List.finRange (k*k)).map fun i =>
    let p := projected labels i
    [D[p.1.val][p.2.val]]

private theorem loaded {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) :
    (indices labels).map (fun i => (words D)[i.val])=returned D labels := by
  simp only [indices,returned,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  let p := projected labels i
  simp only [words,Vector.getElem_ofFn]
  change [D[(finProdFinEquiv.symm (finProdFinEquiv p)).1.val][(finProdFinEquiv.symm (finProdFinEquiv p)).2.val]]=_
  exact congrArg (fun q : Fin m × Fin m => [D[q.1.val][q.2.val]]) (finProdFinEquiv.symm_apply_apply p)

private def marshalling {R : Type*} [Semiring R] (m k : R) : R := 32*(m*m+k*k)+16*(m+k)+12

def copy {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) (source : Bits) :
    Option (AddressedVectorRead.Gathered 1) :=
  (AddressedVectorSetup.gather [] (words D) (indices labels) source).map fun output =>
    {output with operations := output.operations+marshalling m k}

def budget {R : Type*} [Semiring R] (m k : R) : R :=
  AddressedVectorSetup.gatherBudget (m*m) (k*k) (m*m+1) 1+marshalling m k

theorem budget_eval (m k : Polynomial ℕ) (x : ℕ) :
    (budget m k).eval x=budget (m.eval x) (k.eval x) := by
  simp [budget,marshalling,AddressedVectorSetup.gatherBudget_eval]

theorem budget_mono {m k N K : ℕ} (hm : m ≤ N) (hk : k ≤ K) : budget m k ≤ budget N K := by
  dsimp only [budget,marshalling,AddressedVectorSetup.gatherBudget,AddressedVectorSetup.packBudget,
    AddressedVectorSetup.heapBudget,AddressedVectorRead.budget,AddressedVectorRead.keyBudget]
  gcongr

theorem copy_spec {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) (source : Bits) :
    ∃ output, copy D labels source=some output ∧ output.words=returned D labels ∧
      output.state.source=source ∧ output.operations ≤ budget m k := by
  have widths (i : Fin (m*m)) : ((words D)[i.val]).length ≤ 1 := by
    simp only [words,Vector.getElem_ofFn,List.length_singleton,le_rfl]
  obtain ⟨output,ran,read,tape,paid⟩ := AddressedVectorSetup.gather_spec
    [] (words D) (indices labels) source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) widths
  refine ⟨{output with operations := output.operations+marshalling m k},?_,read.trans (loaded D labels),tape,?_⟩
  · simp only [copy,ran,Option.map_some]
  · have count : (indices labels).length=k*k := by simp only [indices,List.length_map,List.length_finRange]
    rw [count] at paid
    exact Nat.add_le_add_right paid _

private def restored (k : ℕ) (words : List Bits) : PairFlags k :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (words[(finProdFinEquiv (i,j)).val]?.getD []).headD false

private theorem restored_value {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) :
    restored k (returned D labels)=(MeasuredSurvivorMatrix.run D labels).1 := by
  rw [MeasuredSurvivorMatrix.run_value]
  apply Vector.ext
  intro a ha
  simp only [restored,Vector.getElem_ofFn]
  apply Vector.ext
  intro b hba
  simp only [Vector.getElem_ofFn]
  let p : Fin k × Fin k := (⟨a,ha⟩,⟨b,hba⟩)
  let i : Fin (k*k) := finProdFinEquiv p
  have atWord : i.val < (returned D labels).length := by
    simpa only [returned,List.length_map,List.length_finRange] using i.isLt
  change (((returned D labels)[i.val]?.getD []).headD false)=_
  rw [List.getElem?_eq_getElem atWord]
  simp only [returned,List.getElem_map,List.getElem_finRange,Option.getD_some,List.headD_cons]
  change D[(projected labels i).1.val][(projected labels i).2.val]=_
  simp only [projected,i,Equiv.symm_apply_apply,p]

def run {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) : Option (PairFlags k) × ℕ :=
  match copy D labels [] with
  | none => (none,0)
  | some output => (some (restored k output.words),output.operations+12*k*k+8)

theorem run_spec {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) :
    ∃ fee ≤ budget m k+12*k*k+8, run D labels=(some (MeasuredSurvivorMatrix.run D labels).1,fee) := by
  obtain ⟨output,ran,read,_,paid⟩ := copy_spec D labels []
  refine ⟨output.operations+12*k*k+8,Nat.add_le_add_right (Nat.add_le_add_right paid _) _,?_⟩
  simp only [run,ran,read,restored_value]

def runReusingPack {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) : Option (PairFlags k) × ℕ :=
  match AddressedVectorSetup.readMany [] (words D) (indices labels) [] with
  | none => (none,0)
  | some (values,fee) => (some (restored k values),fee+marshalling m k+12*k*k+8)

def reusedBudget {R : Type*} [Semiring R] (m k : R) : R :=
  AddressedVectorSetup.readManyBudget (m*m) (k*k) (m*m+1) 1+marshalling m k+12*k*k+8

theorem reusedBudget_le (m k : ℕ) : reusedBudget m k ≤ budget m k+12*k*k+8 := by
  unfold reusedBudget budget
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (AddressedVectorSetup.readManyBudget_le_gatherBudget _ _ _ _) _) _) 8

theorem runReusingPack_spec {m k : ℕ} (D : PairFlags m) (labels : Vector (Fin m) k) :
    ∃ fee ≤ reusedBudget m k, runReusingPack D labels=(some (MeasuredSurvivorMatrix.run D labels).1,fee) := by
  have widths (i : Fin (m*m)) : ((words D)[i.val]).length ≤ 1 := by
    simp only [words,Vector.getElem_ofFn,List.length_singleton,le_rfl]
  obtain ⟨fee,paid,ran⟩ := AddressedVectorSetup.readMany_spec
    [] (words D) (indices labels) [] (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) widths
  have count : (indices labels).length=k*k := by simp only [indices,List.length_map,List.length_finRange]
  rw [count] at paid
  refine ⟨fee+marshalling m k+12*k*k+8,Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right paid _) _) _,?_⟩
  simp only [runReusingPack,ran,loaded,restored_value]

theorem reusedBudget_eval (m k : Polynomial ℕ) (x : ℕ) :
    (reusedBudget m k).eval x=reusedBudget (m.eval x) (k.eval x) := by
  simp [reusedBudget,marshalling,AddressedVectorSetup.readManyBudget_eval]

theorem reusedBudget_mono {m k N K : ℕ} (hm : m ≤ N) (hk : k ≤ K) : reusedBudget m k ≤ reusedBudget N K := by
  dsimp only [reusedBudget,marshalling,AddressedVectorSetup.readManyBudget,AddressedVectorSetup.packBudget,
    AddressedVectorSetup.heapBudget,AddressedVectorRead.budget,AddressedVectorRead.keyBudget]
  gcongr

end DirectedFlowCutGap.AddressedSurvivorMatrix
