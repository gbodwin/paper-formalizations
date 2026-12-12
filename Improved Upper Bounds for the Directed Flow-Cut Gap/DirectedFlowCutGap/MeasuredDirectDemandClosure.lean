import DirectedFlowCutGap.MeasuredDirectDemandMask
import DirectedFlowCutGap.PackedResidualMask
import DirectedFlowCutGap.AddressedShortcutMatrix

/-! Check all demands against the single charged closure of the graph
remaining after the compulsory arcs are removed. -/
namespace DirectedFlowCutGap.MeasuredDirectDemandClosure

open BinaryFractionalWalkOracle (Adjacency graph adjacent)
open RationalExactEdgeOracle (Edge)
open RetainedGridState (PairFlags)
open EncodedShortcutReachability (Input)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid labelEq labelEq_value labelEq_paid comparisonCap)

private def eraseCell {n : Nat} (A removed : Adjacency n) (s t : Fin n) : Bool × Nat :=
  let before := adjacent A s t
  let dropped := adjacent removed s t
  (before.1 && !dropped.1,before.2+dropped.2+4)

def residual {n : Nat} (A : Adjacency n) (removed : PairFlags n) : Adjacency n × Nat :=
  table (eraseCell A removed)

theorem residual_graph {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) :
    graph (residual A (DirectDemandWire.mask X)).1 = edgeDeletedGraph (graph A) X := by
  ext s t
  change (table (eraseCell A (DirectDemandWire.mask X))).1[s.val][t.val] = true ↔
    A[s.val][t.val] = true ∧ (s,t) ∉ X
  rw [table_cell]
  simp [eraseCell,adjacent,EncodedArrayStorage.readCallback,DirectDemandWire.mask]

theorem residual_paid {n : Nat} (A : Adjacency n) (removed : PairFlags n) :
    (residual A removed).2 ≤ tableBudget n 40 :=
  table_paid _ (fun _ _ => le_rfl)

private def input {n : Nat} (A : Adjacency n) : Input n :=
  ⟨A,Vector.replicate n true⟩

private theorem closure_value {n : Nat} (A : Adjacency n) (s t : Fin n) :
    (ClosedShortcutMatrix.run (input A)).1[s.val][t.val] = true ↔
      s ≠ t ∧ Nonempty (SimplePath (graph A) s t) := by
  let D := input A
  have all : D.removedSet = Finset.univ := by
    ext v
    simp only [D,input,Input.mem_removedSet,Vector.getElem_replicate,Finset.mem_univ]
  have full : ShortcutReachability.restricted D.graph D.removedSet s t = D.graph := by
    ext u v
    simp [ShortcutReachability.restricted,all]
  have same : D.graph = graph A := rfl
  rw [ClosedShortcutMatrix.run_cell,Input.materialize_cell,Input.shortcut_true,full,same]

private def checkPairs {n : Nat} (read : Fin n → Fin n → Bool × Nat) :
    List (Edge n) → Bool × Nat
  | [] => (true,1)
  | (s,t)::rest =>
    let same := labelEq s t
    let connected := read s t
    if !same.1 && !connected.1 then
      let checked := checkPairs read rest
      (checked.1,same.2+connected.2+checked.2+4)
    else (false,same.2+connected.2+4)

private def checkPairsTail {n : Nat} (read : Fin n → Fin n → Bool × Nat) :
    List (Edge n) → Nat → Bool × Nat
  | [], spent => (true,spent+1)
  | (s,t)::rest, spent =>
    let same := labelEq s t
    let connected := read s t
    let paid := spent+same.2+connected.2+4
    if !same.1 && !connected.1 then checkPairsTail read rest paid
    else (false,paid)

private theorem checkPairsTail_eq {n : Nat} (read : Fin n → Fin n → Bool × Nat)
    (D : List (Edge n)) (spent : Nat) :
    checkPairsTail read D spent = ((checkPairs read D).1,spent+(checkPairs read D).2) := by
  induction D generalizing spent with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨s,t⟩ := pair
    by_cases accepts : (!(labelEq s t).1 && !(read s t).1) = true
    · simp only [checkPairsTail,checkPairs,accepts,ite_true,ih]
      congr 1
      omega
    · simp [checkPairsTail,checkPairs,accepts,Nat.add_assoc]

private def checkPairsFast {n : Nat} (read : Fin n → Fin n → Bool × Nat)
    (D : List (Edge n)) : Bool × Nat :=
  checkPairsTail read D 0

/-- The compiled loop accumulates the fees of the reached ordered demands
in tail position and returns at the same first refusal. -/
@[csimp] theorem checkPairs_compiler_eq : @checkPairs = @checkPairsFast := by
  funext n read D
  simpa only [checkPairsFast,Nat.zero_add,Prod.mk.eta] using (checkPairsTail_eq read D 0).symm

private theorem checkPairs_value {n : Nat} (C : PairFlags n)
    (read : Fin n → Fin n → Bool × Nat)
    (readCorrect : ∀ s t, (read s t).1 = C[s.val][t.val]) (D : List (Edge n)) :
    (checkPairs read D).1 = true ↔
      ∀ p ∈ D, p.1 ≠ p.2 ∧ C[p.1.val][p.2.val] = false := by
  induction D with
  | nil => simp [checkPairs]
  | cons p rest ih =>
    obtain ⟨s,t⟩ := p
    simp only [checkPairs,labelEq_value,readCorrect,
      List.forall_mem_cons]
    split
    · rename_i yes
      simp at yes
      simp [yes,ih]
    · rename_i no
      simp at no
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨⟨different,unreachable⟩,_⟩
      have reachable := no different
      rw [unreachable] at reachable
      contradiction

private theorem checkPairs_paid {n fee : Nat} (read : Fin n → Fin n → Bool × Nat)
    (readPaid : ∀ s t, (read s t).2 ≤ fee) (D : List (Edge n)) :
    (checkPairs read D).2 ≤ D.length*(comparisonCap n+fee+4)+1 := by
  induction D with
  | nil => simp [checkPairs]
  | cons p rest ih =>
    obtain ⟨s,t⟩ := p
    have eqPaid := labelEq_paid s t
    have look := readPaid s t
    simp only [checkPairs,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> omega

theorem packed_residual_value {n : Nat} (A : Adjacency n) (removed : PairFlags n) :
    (PackedResidualMask.run A removed).1 = (residual A removed).1 := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let s : Fin n := ⟨i,hi⟩
  let t : Fin n := ⟨j,hj⟩
  change (PackedResidualMask.run A removed).1[s.val][t.val] =
    (table (eraseCell A removed)).1[s.val][t.val]
  rw [PackedResidualMask.run_cell,table_cell]
  rfl

private def checksFrom {n : Nat} {Bank : Type} (intact : Adjacency n × Nat) (D : List (Edge n))
    (close : Input n → PairFlags n × Nat)
    (pack : PairFlags n → Bank × Nat) (read : Bank → Fin n → Fin n → Bool × Nat) : Bool × Nat :=
  let closed := close (input intact.1)
  let stored := pack closed.1
  let guarded := checkPairs (read stored.1) D
  (guarded.1,intact.2+closed.2+stored.2+guarded.2+4)

def checks {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) : Bool × Nat :=
  checksFrom (residual A removed) D ClosedShortcutMatrix.run
    ClosedBooleanMatrix.encode ClosedBooleanMatrix.read

def packedChecks {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) : Bool × Nat :=
  checksFrom (PackedResidualMask.run A removed) D AddressedShortcutMatrix.runWithAddressedFlags
    (fun matrix => AddressedClosedBooleanMatrix.pack matrix []) AddressedClosedBooleanMatrix.read

private def residualFromFlags {n : Nat} (graphRead cutRead : Edge n → Bool × Nat) : Adjacency n × Nat :=
  table fun s t =>
    let before := graphRead (s,t)
    let excluded := cutRead (s,t)
    (before.1 && !excluded.1,before.2+excluded.2+4)

/-- Form the residual from the existing graph and cut stores. The usual
addressed closure and ordered demand tests consume the resulting flags. -/
def packedChecksFromFlags {n : Nat} (D : List (Edge n)) (graphRead cutRead : Edge n → Bool × Nat) : Bool × Nat :=
  checksFrom (residualFromFlags graphRead cutRead) D AddressedShortcutMatrix.runWithAddressedFlags
    (fun matrix => AddressedClosedBooleanMatrix.pack matrix []) AddressedClosedBooleanMatrix.read

private def packedChecksRetained {n : Nat} (A : Adjacency n)
    (D : List (Edge n)) (removed : PairFlags n) : Bool × Nat :=
  checksFrom (PackedResidualMask.run A removed) D AddressedShortcutMatrix.runWithAddressedFlags
    (fun matrix => AddressedClosedBooleanMatrix.packRetained matrix []) AddressedClosedBooleanMatrix.readRetained

private def packedChecksFromFlagsRetained {n : Nat} (D : List (Edge n))
    (graphRead cutRead : Edge n → Bool × Nat) : Bool × Nat :=
  checksFrom (residualFromFlags graphRead cutRead) D AddressedShortcutMatrix.runWithAddressedFlags
    (fun matrix => AddressedClosedBooleanMatrix.packRetained matrix []) AddressedClosedBooleanMatrix.readRetained

private theorem checksFrom_retained {n : Nat} (intact : Adjacency n × Nat) (D : List (Edge n))
    (close : Input n → PairFlags n × Nat) :
    checksFrom intact D close (fun matrix => AddressedClosedBooleanMatrix.packRetained matrix [])
      AddressedClosedBooleanMatrix.readRetained =
    checksFrom intact D close (fun matrix => AddressedClosedBooleanMatrix.pack matrix [])
      AddressedClosedBooleanMatrix.read := by
  have readSame (matrix : PairFlags n) :
      AddressedClosedBooleanMatrix.readRetained (m := n) (AddressedClosedBooleanMatrix.packRetained matrix []).1 =
        AddressedClosedBooleanMatrix.read (m := n) (AddressedClosedBooleanMatrix.pack matrix []).1 := by
    funext s t
    exact AddressedClosedBooleanMatrix.readRetained_pack matrix [] s t
  simp only [checksFrom, AddressedClosedBooleanMatrix.packRetained_fee, readSame]

/-- Reuse the prepared heap when reading the final closure, with the same
Boolean result and recorded fee. -/
@[csimp] theorem packedChecks_compiler_eq : @packedChecks = @packedChecksRetained := by
  funext n A D removed
  exact (checksFrom_retained _ _ _).symm

/-- The addressed graph-and-cut path also retains the final closure heap. -/
@[csimp] theorem packedChecksFromFlags_compiler_eq :
    @packedChecksFromFlags = @packedChecksFromFlagsRetained := by
  funext n D graphRead cutRead
  exact (checksFrom_retained _ _ _).symm

def residualReadBudget {R : Type*} [Semiring R] (n graphCap cutCap : R) : R :=
  tableBudget n (graphCap+cutCap+4)

theorem packedChecksFromFlags_refines {n graphCap cutCap : Nat}
    (A removed : Adjacency n) (D : List (Edge n)) (graphRead cutRead : Edge n → Bool × Nat)
    (graphValue : ∀ e, (graphRead e).1 = A[e.1.val][e.2.val])
    (cutValue : ∀ e, (cutRead e).1 = removed[e.1.val][e.2.val])
    (graphPaid : ∀ e, (graphRead e).2 ≤ graphCap) (cutPaid : ∀ e, (cutRead e).2 ≤ cutCap) :
    (packedChecksFromFlags D graphRead cutRead).1 = (packedChecks A D removed).1 ∧
    (packedChecksFromFlags D graphRead cutRead).2 ≤
      (packedChecks A D removed).2+residualReadBudget n graphCap cutCap := by
  let cell := fun (s t : Fin n) =>
    ((graphRead (s,t)).1 && !(cutRead (s,t)).1,(graphRead (s,t)).2+(cutRead (s,t)).2+4)
  have rows : (residualFromFlags graphRead cutRead).1 = (PackedResidualMask.run A removed).1 := by
    apply Vector.ext
    intro s hs
    apply Vector.ext
    intro t ht
    let u : Fin n := ⟨s,hs⟩
    let v : Fin n := ⟨t,ht⟩
    change (table cell).1[u.val][v.val] = (PackedResidualMask.run A removed).1[u.val][v.val]
    rw [table_cell,PackedResidualMask.run_cell]
    simp only [cell,graphValue (u,v),cutValue (u,v)]
  have one (s t : Fin n) : (cell s t).2 ≤ graphCap+cutCap+4 := by
    exact Nat.add_le_add_right (Nat.add_le_add (graphPaid (s,t)) (cutPaid (s,t))) 4
  have paid : (residualFromFlags graphRead cutRead).2 ≤ residualReadBudget n graphCap cutCap :=
    table_paid cell one
  unfold packedChecksFromFlags packedChecks checksFrom
  dsimp only
  rw [rows]
  exact ⟨rfl,by omega⟩

theorem packedChecks_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) :
    (packedChecks A D removed).1 = (checks A D removed).1 := by
  simp only [packedChecks,checks,checksFrom,packed_residual_value,AddressedShortcutMatrix.runWithAddressedFlags_matches]
  rw [Bool.eq_iff_iff,checkPairs_value _ _ (fun s t => AddressedClosedBooleanMatrix.read_value _ [] s t),
    checkPairs_value _ _ (fun s t => ClosedBooleanMatrix.read_value _ s t)]

theorem checks_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    (checks A D (DirectDemandWire.mask X)).1 = true ↔
      IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  simp only [checks,checksFrom]
  rw [checkPairs_value _ _ (fun s t => ClosedBooleanMatrix.read_value _ s t)]
  have path {s t : Fin n} (separate : s ≠ t) :
      (ClosedShortcutMatrix.run (input (residual A (DirectDemandWire.mask X)).1)).1[s.val][t.val] = false ↔
        EdgeCutsPair (graph A) X s t := by
    let R := (residual A (DirectDemandWire.mask X)).1
    let bit := (ClosedShortcutMatrix.run (input R)).1[s.val][t.val]
    have connected : bit = true ↔ Nonempty (SimplePath (edgeDeletedGraph (graph A) X) s t) := by
      unfold bit
      rw [closure_value]
      rw [residual_graph A X]
      exact ⟨fun reached => reached.2,fun reached => ⟨separate,reached⟩⟩
    rw [edgeCutsPair_iff_edgeDeletedGraph, ← connected]
    change bit = false ↔ ¬ bit = true
    generalize bit = observed
    cases observed <;> decide
  constructor
  · intro all s t demand
    have yes := all (s,t) demand
    exact (path yes.1).mp yes.2
  · intro feasible e demand
    obtain ⟨s,t⟩ := e
    have separated := feasible s t demand
    have distinct : s ≠ t := by
      rintro rfl
      exact not_edgeCutsPair_self _ _ _ separated
    exact ⟨distinct,(path distinct).mpr separated⟩

private def checkBudget {R : Type*} [Semiring R]
    (vertices demands residualCost closeCost packCost readCost : R) : R :=
  residualCost+closeCost+packCost+(demands*(comparisonCap vertices+readCost+4)+1)+4

def checksBudget {R : Type*} [Semiring R] (vertices demands : R) : R :=
  checkBudget vertices demands (tableBudget vertices 40) (ClosedShortcutMatrix.budget vertices)
    (ClosedBooleanMatrix.encodeBudget vertices) (ClosedBooleanMatrix.readBudget vertices)

def packedChecksBudget {R : Type*} [Semiring R] (vertices demands : R) : R :=
  checkBudget vertices demands (PackedResidualMask.budget vertices)
    (AddressedShortcutMatrix.addressedFlagsBudget vertices)
    (AddressedClosedBooleanMatrix.packBudget vertices) (AddressedClosedBooleanMatrix.readBudget vertices)

private theorem checkBudget_eval (n d residue close pack read : Polynomial Nat) (x : Nat) :
    (checkBudget n d residue close pack read).eval x =
      checkBudget (n.eval x) (d.eval x) (residue.eval x) (close.eval x) (pack.eval x) (read.eval x) := by
  simp only [checkBudget,comparisonCap,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]

theorem checksBudget_eval (n d : Polynomial Nat) (x : Nat) :
    (checksBudget n d).eval x = checksBudget (n.eval x) (d.eval x) := by
  simp only [checksBudget,checkBudget_eval,tableBudget,BinaryArrayBatch.childCeiling,
    ClosedShortcutMatrix.budget_eval,ClosedBooleanMatrix.encodeBudget_eval,ClosedBooleanMatrix.readBudget_eval,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_one,Polynomial.eval_zero]

theorem packedChecksBudget_eval (n d : Polynomial Nat) (x : Nat) :
    (packedChecksBudget n d).eval x = packedChecksBudget (n.eval x) (d.eval x) := by
  simp only [packedChecksBudget,checkBudget_eval,PackedResidualMask.budget_eval,
    AddressedShortcutMatrix.addressedFlagsBudget_eval,AddressedClosedBooleanMatrix.packBudget_eval,
    AddressedClosedBooleanMatrix.readBudget_eval]

private theorem checkBudget_mono {n d m e r s c f p q u v : Nat}
    (vertices : n ≤ m) (demands : d ≤ e) (residue : r ≤ s) (close : c ≤ f)
    (pack : p ≤ q) (read : u ≤ v) :
    checkBudget n d r c p u ≤ checkBudget m e s f q v := by
  unfold checkBudget comparisonCap
  gcongr

theorem checksBudget_mono {n d m e : Nat} (vertices : n ≤ m) (demands : d ≤ e) :
    checksBudget n d ≤ checksBudget m e := by
  have close := ClosedShortcutMatrix.budget_mono vertices
  unfold checksBudget
  apply checkBudget_mono vertices demands _ close
  · unfold ClosedBooleanMatrix.encodeBudget
    gcongr
  · unfold ClosedBooleanMatrix.readBudget
    gcongr
  · unfold tableBudget BinaryArrayBatch.childCeiling
    gcongr

theorem packedChecksBudget_mono {n d m e : Nat} (vertices : n ≤ m) (demands : d ≤ e) :
    packedChecksBudget n d ≤ packedChecksBudget m e := by
  have close := AddressedShortcutMatrix.addressedFlagsBudget_mono vertices
  have pack := AddressedClosedBooleanMatrix.packBudget_mono vertices
  have read := AddressedClosedBooleanMatrix.readBudget_mono vertices
  apply checkBudget_mono vertices demands _ close pack read
  unfold PackedResidualMask.budget tableBudget BinaryArrayBatch.childCeiling
  gcongr

private theorem checksFrom_paid {n residualFee closeFee packFee readFee : Nat} {Bank : Type}
    (intact : Adjacency n × Nat) (D : List (Edge n)) (close : Input n → PairFlags n × Nat)
    (pack : PairFlags n → Bank × Nat) (read : Bank → Fin n → Fin n → Bool × Nat)
    (residualPaid : intact.2 ≤ residualFee) (closePaid : ∀ input, (close input).2 ≤ closeFee)
    (packPaid : ∀ matrix, (pack matrix).2 ≤ packFee)
    (readPaid : ∀ matrix s t, (read (pack matrix).1 s t).2 ≤ readFee) :
    (checksFrom intact D close pack read).2 ≤
      checkBudget n D.length residualFee closeFee packFee readFee := by
  have closed := closePaid (input intact.1)
  have stored := packPaid (close (input intact.1)).1
  have checked := checkPairs_paid _ (readPaid (close (input intact.1)).1) D
  unfold checksFrom checkBudget
  dsimp only
  omega

theorem checks_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) :
    (checks A D removed).2 ≤ checksBudget n D.length :=
  checksFrom_paid _ _ _ _ _ (residual_paid A removed) ClosedShortcutMatrix.run_paid
    ClosedBooleanMatrix.encode_paid ClosedBooleanMatrix.read_paid

theorem packedChecks_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) :
    (packedChecks A D removed).2 ≤ packedChecksBudget n D.length :=
  checksFrom_paid _ _ _ _ _ (PackedResidualMask.run_paid A removed)
    AddressedShortcutMatrix.runWithAddressedFlags_paid (fun A => AddressedClosedBooleanMatrix.pack_paid A [])
    (fun A => AddressedClosedBooleanMatrix.read_paid A [])

end DirectedFlowCutGap.MeasuredDirectDemandClosure
