import DirectedFlowCutGap.RationalClippedThresholdDistance

/-! Exact binary table refinement when the graph length reader changes.
The new readers may incur extra charges for each reached extension. -/
namespace DirectedFlowCutGap.AddressedCertificateDistances

open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open BinaryFractionalWalkOracle
open RationalEdgeThresholds (Weights)
open RationalClippedThresholdDistance (Rows prepareRows)

variable {n cap : Nat} {new old : Cost n}

private theorem extend_refines
    (same : ∀ e, (new e).1 = (old e).1) (paid : ∀ e, (new e).2 ≤ (old e).2 + cap)
    (u v : Fin n) (q : Candidate n) :
    (extend new u v q).1 = (extend old u v q).1 ∧
      (extend new u v q).2 ≤ (extend old u v q).2 + cap := by
  simp only [extend,same (u,v)]
  have fee := paid (u,v)
  exact ⟨True.intro,by omega⟩

private theorem scan_refines
    (same : ∀ e, (new e).1 = (old e).1) (paid : ∀ e, (new e).2 ≤ (old e).2 + cap)
    (A : Adjacency n) (u : Fin n) (table : Table n) :
    (scan A new u table).1 = (scan A old u table).1 ∧
      (scan A new u table).2 ≤ (scan A old u table).2 + table.length*cap := by
  induction table with
  | nil => simp [scan]
  | cons entry rest ih =>
    obtain ⟨v,q⟩ := entry
    obtain ⟨agrees,spent⟩ := extend_refines same paid u v q
    have earlier := ih.2
    simp only [scan,ih.1,agrees,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> exact ⟨rfl,by omega⟩

private theorem vertex_refines
    (same : ∀ e, (new e).1 = (old e).1) (paid : ∀ e, (new e).2 ≤ (old e).2 + cap)
    (A : Adjacency n) (t u : Fin n) (table : Table n) :
    (atVertex A new t u table).1 = (atVertex A old t u table).1 ∧
      (atVertex A new t u table).2 ≤ (atVertex A old t u table).2 + table.length*cap := by
  have compare := scan_refines same paid A u table
  simp only [atVertex,compare.1]
  split
  · exact ⟨rfl,Nat.le_add_right _ _⟩
  · exact ⟨rfl,by have h := compare.2; omega⟩

private theorem pass_refines
    (same : ∀ e, (new e).1 = (old e).1) (paid : ∀ e, (new e).2 ≤ (old e).2 + cap)
    (A : Adjacency n) (t : Fin n) (table : Table n) (vs : List (Fin n)) :
    (pass A new t table vs).1 = (pass A old t table vs).1 ∧
      (pass A new t table vs).2 ≤ (pass A old t table vs).2 + vs.length*(table.length*cap) := by
  induction vs with
  | nil => simp [BinaryFractionalWalkOracle.pass]
  | cons u rest ih =>
    have point := vertex_refines same paid A t u table
    have current := point.2
    have earlier := ih.2
    simp only [BinaryFractionalWalkOracle.pass,point.1,ih.1,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> exact ⟨rfl,by omega⟩

theorem rounds_refines
    (same : ∀ e, (new e).1 = (old e).1) (paid : ∀ e, (new e).2 ≤ (old e).2 + cap)
    (A : Adjacency n) (t : Fin n) (vs fuel : List (Fin n)) :
    (rounds vs A new t fuel).1 = (rounds vs A old t fuel).1 ∧
      (rounds vs A new t fuel).2 ≤
        (rounds vs A old t fuel).2 + fuel.length*(vs.length*((vs.length+1)*cap)) := by
  induction fuel with
  | nil => simp [rounds]
  | cons step rest ih =>
    let saved := (rounds vs A old t rest).1
    have advance := pass_refines same paid A t saved vs
    have count := BinaryFractionalWalkBounds.rounds_length vs A old t rest
    have h := Nat.mul_le_mul_left vs.length (Nat.mul_le_mul_right cap count)
    have earlier := ih.2
    have later := advance.2
    simp only [rounds,ih.1,List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only [saved] at advance later
    rw [advance.1]
    simp only [Nat.add_mul,Nat.one_mul] at earlier later h
    exact ⟨rfl,by omega⟩

private def column {n : Nat} (A : Adjacency n) (cost : Cost n) (t : Fin n) :
    Vector (Option BinaryRational.Fraction) n × Nat :=
  let E := (ResidualSearch.Enumeration.fin n).vertices
  let retained := rounds E A cost t E
  let reached := Vector.ofFn fun s => lookup s retained.1
  (reached.map fun r => r.1.map (·.cost),retained.2 + (∑ s : Fin n, (reached.get s).2) + n + 1)

private theorem column_refines
    (same : ∀ e, (new e).1 = (old e).1) (paid : ∀ e, (new e).2 ≤ (old e).2 + cap)
    (A : Adjacency n) (t : Fin n) :
    (column A new t).1 = (column A old t).1 ∧
      (column A new t).2 ≤ (column A old t).2 + n*(n*((n+1)*cap)) := by
  let E := ResidualSearch.Enumeration.fin n
  have both := rounds_refines same paid A t E.vertices E.vertices
  have len : E.vertices.length = n := by rw [E.length_eq_card,Fintype.card_fin]
  have fee := both.2
  rw [len] at fee
  have value := both.1
  dsimp only [E] at value fee
  simp only [column,value]
  exact ⟨True.intro,by omega⟩

def table {n : Nat} (A : Adjacency n) (cost : Cost n) : Rows n × Nat :=
  let columns := Vector.ofFn (column A cost)
  (columns.map Prod.fst,(∑ t : Fin n, (columns.get t).2)+n+1)

def readBudget {R : Type*} [Semiring R] (n cap : R) : R := n*(n*(n*((n+1)*cap)))

theorem readBudget_eval (n cap : Polynomial Nat) (span : Nat) :
    (readBudget n cap).eval span = readBudget (n.eval span) (cap.eval span) := by
  simp only [readBudget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]

theorem readBudget_mono {n m cap limit : Nat} (dims : n ≤ m) (read : cap ≤ limit) :
    readBudget n cap ≤ readBudget m limit := by
  unfold readBudget
  exact Nat.mul_le_mul dims (Nat.mul_le_mul dims (Nat.mul_le_mul dims
    (Nat.mul_le_mul (Nat.add_le_add_right dims 1) read)))

theorem table_refines {n cap : Nat} (A : Adjacency n) (w : Weights n) (read : Cost n)
    (same : ∀ e, (read e).1 = (RationalEdgeThresholds.cost w e).1)
    (paid : ∀ e, (read e).2 ≤ cap) :
    (table A read).1 = (prepareRows A w).1 ∧
      (table A read).2 ≤ (prepareRows A w).2 + readBudget n cap := by
  let old := RationalEdgeThresholds.cost w
  have more (e) : (read e).2 ≤ (old e).2 + cap :=
    (paid e).trans (Nat.le_add_left _ _)
  have compare (t : Fin n) := column_refines same more A t
  have base : table A old = prepareRows A w := rfl
  rw [← base]
  have columns : (fun t => (column A read t).1) = (fun t => (column A old t).1) :=
    funext fun t => (compare t).1
  constructor
  · simpa only [table,Vector.map_ofFn,Function.comp_def] using congrArg Vector.ofFn columns
  · have fee := Finset.sum_le_sum (s := Finset.univ) (fun t _ => (compare t).2)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at fee
    simp only [table,Vector.get_ofFn,readBudget]
    change (∑ t : Fin n, (column A read t).2) ≤
      (∑ t : Fin n, (column A (RationalEdgeThresholds.cost w) t).2) + n*(n*(n*((n+1)*cap))) at fee
    dsimp only [old]
    omega

end DirectedFlowCutGap.AddressedCertificateDistances
