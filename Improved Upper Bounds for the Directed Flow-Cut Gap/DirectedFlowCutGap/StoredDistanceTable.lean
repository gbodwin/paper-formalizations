import DirectedFlowCutGap.StoredGraphWalk
import DirectedFlowCutGap.CachedDistanceTable

/-! One addressed graph store serves every target's binary distance walk.
The public result retains the original rational words and table layout. -/
namespace DirectedFlowCutGap.StoredDistanceTable

open scoped BigOperators
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights cost)
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated

variable {n : Nat}

private def column (store : PhysicalAllowanceFields.Store) (target : Fin n) :
    Vector (Option Fraction) n × Nat :=
  let vertices := (ResidualSearch.Enumeration.fin n).vertices
  let kept := StoredWalkRead.rounds vertices (StoredGraphWalk.readArc store) target vertices
  let reached := Vector.ofFn fun source => BinaryFractionalWalkOracle.lookup source kept.1
  (reached.map fun value => value.1.map (·.cost),kept.2+(∑ source : Fin n, (reached.get source).2)+n+1)

def columnReadBudget (n width : Nat) : Nat := n*(n*((n+1)*StoredGraphWalk.readBudget n width))

theorem columnReadBudget_mono {n m width bound : Nat} (vertices : n ≤ m) (widths : width ≤ bound) :
    columnReadBudget n width ≤ columnReadBudget m bound := by
  have reads := StoredGraphWalk.readBudget_mono vertices widths
  unfold columnReadBudget
  gcongr

private theorem column_refines (A : Adjacency n) (w : Weights n) (target : Fin n) {width : Nat}
    (dimension : n.size ≤ width) (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    let store := (PhysicalAllowanceFields.prepare A w).1
    (column store target).1 = (CachedDistanceTable.binaryColumn A w target).1 ∧
      (column store target).2 ≤ (CachedDistanceTable.binaryColumn A w target).2+columnReadBudget n width := by
  let E := ResidualSearch.Enumeration.fin n
  have vertexCount : E.vertices.length = n := by rw [E.length_eq_card,Fintype.card_fin]
  obtain ⟨same,paid⟩ := StoredGraphWalk.rounds_spec E.vertices A w target E.vertices dimension sizes
  change (StoredWalkRead.rounds E.vertices (StoredGraphWalk.readArc (PhysicalAllowanceFields.prepare A w).1)
      target E.vertices).1 = (BinaryFractionalWalkOracle.rounds E.vertices A (cost w) target E.vertices).1 at same
  change (StoredWalkRead.rounds E.vertices (StoredGraphWalk.readArc (PhysicalAllowanceFields.prepare A w).1)
      target E.vertices).2 ≤ (BinaryFractionalWalkOracle.rounds E.vertices A (cost w) target E.vertices).2+
      E.vertices.length*(E.vertices.length*((E.vertices.length+1)*StoredGraphWalk.readBudget n width)) at paid
  rw [vertexCount] at paid
  dsimp only [column,CachedDistanceTable.binaryColumn,columnReadBudget]
  dsimp only [E] at same paid
  rw [same]
  exact ⟨rfl,by omega⟩

private def tableFromStore (stored : PhysicalAllowanceFields.Store × Nat) :
    Vector (Vector (Option Fraction) n) n × Nat :=
  let columns := Vector.ofFn (column stored.1)
  (columns.map Prod.fst,stored.2+(∑ target : Fin n, (columns.get target).2)+n+1)

def binaryTable (A : Adjacency n) (w : Weights n) : Vector (Vector (Option Fraction) n) n × Nat :=
  tableFromStore (PhysicalAllowanceFields.prepare A w)

def binaryTableFlat (A : Adjacency n) (w : Vector Fraction (n*n)) : Vector (Vector (Option Fraction) n) n × Nat :=
  tableFromStore (PhysicalAllowanceFields.prepareFlat A w)

/-- Retain the exact graph bank already used for the source distance table. -/
def binaryTableFlatWithStore (A : Adjacency n) (w : Vector Fraction (n*n)) :
    (Vector (Vector (Option Fraction) n) n × PhysicalAllowanceFields.Store) × Nat :=
  let stored := PhysicalAllowanceFields.prepareFlat A w
  let table := tableFromStore stored
  ((table.1,stored.1),table.2)

theorem binaryTableFlatWithStore_refines (A : Adjacency n) (w : Vector Fraction (n*n)) :
    ((binaryTableFlatWithStore A w).1.1,(binaryTableFlatWithStore A w).2) = binaryTableFlat A w ∧
      (binaryTableFlatWithStore A w).1.2 = (PhysicalAllowanceFields.prepareFlat A w).1 :=
  ⟨rfl,rfl⟩

theorem binaryTableFlat_compares (A : Adjacency n) (w : Weights n) :
    (binaryTableFlat A w.flatten).1 = (binaryTable A w).1 ∧
      (binaryTableFlat A w.flatten).2 ≤ (binaryTable A w).2 := by
  simp only [binaryTableFlat,binaryTable,tableFromStore,PhysicalAllowanceFields.prepareFlat_state,true_and]
  have setup := PhysicalAllowanceFields.prepareFlat_le A w
  omega

theorem binaryTable_refines (A : Adjacency n) (w : Weights n) {width : Nat}
    (dimension : n.size ≤ width) (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (binaryTable A w).1 = (CachedDistanceTable.binaryTable A w).1 ∧
      (binaryTable A w).2 ≤ PhysicalAllowanceFields.prepareBudget n width+
        (CachedDistanceTable.binaryTable A w).2+n*columnReadBudget n width := by
  let store := PhysicalAllowanceFields.prepare A w
  have installation : store.2 ≤ PhysicalAllowanceFields.prepareBudget n width :=
    PhysicalAllowanceFields.prepare_paid A w dimension sizes
  constructor
  · apply Vector.ext
    intro i hi
    simp only [binaryTable,tableFromStore,CachedDistanceTable.binaryTable,Vector.getElem_map,Vector.getElem_ofFn]
    exact (column_refines A w ⟨i,hi⟩ dimension sizes).1
  · have columns : (∑ t : Fin n, (column store.1 t).2) ≤
        (∑ t : Fin n, (CachedDistanceTable.binaryColumn A w t).2)+n*columnReadBudget n width := by
      calc
        _ ≤ ∑ t : Fin n, ((CachedDistanceTable.binaryColumn A w t).2+columnReadBudget n width) :=
          Finset.sum_le_sum (fun t _ => (column_refines A w t dimension sizes).2)
        _ = _ := by simp [Finset.sum_add_distrib]
    simp only [binaryTable,tableFromStore,CachedDistanceTable.binaryTable,Vector.get_ofFn]
    change store.2+(∑ t : Fin n, (column store.1 t).2)+n+1 ≤ _
    omega

theorem binaryTableFlat_refines (A : Adjacency n) (w : Weights n) {width : Nat}
    (dimension : n.size ≤ width) (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (binaryTableFlat A w.flatten).1 = (CachedDistanceTable.binaryTable A w).1 ∧
      (binaryTableFlat A w.flatten).2 ≤ PhysicalAllowanceFields.prepareBudget n width+
        (CachedDistanceTable.binaryTable A w).2+n*columnReadBudget n width := by
  obtain ⟨same,paid⟩ := binaryTableFlat_compares A w
  obtain ⟨right,work⟩ := binaryTable_refines A w dimension sizes
  exact ⟨same.trans right,paid.trans work⟩

def tableBudget (n width : Nat) : Nat :=
  PhysicalAllowanceFields.prepareBudget n width+n*(CachedDistanceTable.columnWork n width+columnReadBudget n width)+n+1

theorem binaryTable_paid (A : Adjacency n) (w : Weights n) {width : Nat}
    (dimension : n.size ≤ width) (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (binaryTable A w).2 ≤ tableBudget n width := by
  have refined := (binaryTable_refines A w dimension sizes).2
  have previous := CachedDistanceTable.binaryTable_paid A w sizes
  unfold tableBudget
  rw [Nat.mul_add]
  omega

end DirectedFlowCutGap.StoredDistanceTable
