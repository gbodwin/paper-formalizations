import DirectedFlowCutGap.RationalSparsestEdgeDistances
import DirectedFlowCutGap.BinaryFractionalWalkBounds
import DirectedFlowCutGap.MeasuredBinaryRationalDecode

/-! Each target reuses one retained minimum-walk table. Distance-only clients
need not extract a path for every source. -/
namespace DirectedFlowCutGap.CachedDistanceTable

open scoped BigOperators NNRat ENNReal
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private theorem walk_costs {V : Type} [Fintype V] [DecidableEq V]
    (E : ResidualSearch.Enumeration V) (G : Digraph V) [DecidableRel G.Adj]
    (cost : V × V → ℚ) (nonnegative : ∀ e, 0 ≤ cost e) (s t : V) :
    (FractionalCoverWalkOracle.minimize E G cost s t).1.map (·.cost) =
      (FractionalCoverPathOracle.shortest E G cost s t).1.map (·.cost) := by
  cases found : (FractionalCoverWalkOracle.minimize E G cost s t).1 with
  | none =>
    unfold FractionalCoverPathOracle.shortest
    dsimp only
    split
    · rfl
    · rename_i _ impossible
      rw [found] at impossible
      contradiction
  | some q =>
    let valid := FractionalCoverWalkOracle.minimize_valid E G cost s t found
    let recovered := FractionalCoverPathOracle.recover E G cost s t q.edges valid.1
    have shortest : (FractionalCoverPathOracle.shortest E G cost s t).1 = some recovered.1 := by
      unfold FractionalCoverPathOracle.shortest
      dsimp only
      split
      · rename_i impossible
        rw [found] at impossible
        contradiction
      · rename_i q' chosen
        have same := Option.some.inj (chosen.symm.trans found)
        subst q'
        rfl
    obtain ⟨path,_,written⟩ := FractionalCoverPathOracle.recover_valid E G cost s t q.edges valid.1
    obtain ⟨r,minimum,dominates⟩ :=
      FractionalCoverWalkOracle.minimize_le_path E G cost nonnegative s t path
    have same : q = r := Option.some.inj (found.symm.trans minimum)
    rw [← same,← written] at dominates
    have cheaper : recovered.1.cost ≤ q.cost := by
      have cap := FractionalCoverPathOracle.recover_cost_le E G cost nonnegative s t q.edges valid.1
      exact cap.trans_eq valid.2.1.symm
    simp only [shortest,Option.map_some,Option.some.injEq]
    exact le_antisymm dominates cheaper

private def rationalCost {n : Nat} (q : BinaryFractionalWalkOracle.Candidate n) : ℚ≥0 :=
  (BinaryRational.decode q.cost).value

private theorem option_cast_injective : Function.Injective (Option.map (fun q : ℚ≥0 => (q : ℚ))) := by
  intro x y eq
  cases x <;> cases y <;> simp_all only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq]
  exact NNRat.coe_injective eq

private theorem binary_costs {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    let E := ResidualSearch.Enumeration.fin n
    let cost := RationalEdgeThresholds.cost w
    (BinaryFractionalWalkOracle.minimize E A cost s t).1.map rationalCost =
      RationalSparsestEdgeDistances.distance A w (s,t) := by
  intro E cost
  let G := BinaryFractionalWalkOracle.graph A
  let raw := BinaryFractionalWalkOracle.decodeCost cost
  let _ : DecidableRel G.Adj := by dsimp only [G]; infer_instance
  have nonnegative (e : Fin n × Fin n) : 0 ≤ FractionalCoverRawCore.rational (raw e) := NNRat.coe_nonneg _
  have walk := congrArg Prod.fst (FractionalCoverRawOracle.minimize_refines E G raw s t)
  have path := congrArg Prod.fst (FractionalCoverRawOracle.shortest_refines E G raw s t)
  change ((FractionalCoverRawOracle.minimize E G raw s t).1.map FractionalCoverRawOracle.decode) = _ at walk
  change ((FractionalCoverRawOracle.shortest E G raw s t).1.map FractionalCoverRawOracle.decode) = _ at path
  rw [← BinaryFractionalWalkOracle.minimize_decode] at walk
  rw [← BinaryFractionalWalkOracle.shortest_decode] at path
  have compared := (congrArg (Option.map (·.cost)) walk).trans
    ((walk_costs E G (fun e => FractionalCoverRawCore.rational (raw e)) nonnegative s t).trans
      (congrArg (Option.map (·.cost)) path).symm)
  apply option_cast_injective
  simpa only [RationalSparsestEdgeDistances.distance,Option.map_map,Function.comp_def,
    rationalCost,BinaryFractionalWalkOracle.decode,FractionalCoverRawOracle.decode,
    FractionalCoverRawCore.rational] using compared

/-- The retained binary stage records one bounded-walk search and all its
source lookups. Rational normalization is outside this recorded charge. -/
def binaryColumn {n : Nat} (A : Adjacency n) (w : Weights n) (t : Fin n) :
    Vector (Option BinaryRational.Fraction) n × Nat :=
  let E := (ResidualSearch.Enumeration.fin n).vertices
  let retained := BinaryFractionalWalkOracle.rounds E A (RationalEdgeThresholds.cost w) t E
  let reached := Vector.ofFn fun s => BinaryFractionalWalkOracle.lookup s retained.1
  (reached.map fun r => r.1.map (·.cost), retained.2 + (∑ s : Fin n, (reached.get s).2) + n + 1)

theorem binaryColumn_value {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    ((binaryColumn A w t).1.get s).map (fun f => (BinaryRational.decode f).value) =
      RationalSparsestEdgeDistances.distance A w (s,t) := by
  simp only [binaryColumn,Vector.get_map,Vector.get_ofFn,Option.map_map]
  exact binary_costs A w s t

def columnWork (n width : Nat) : Nat :=
  BinaryFractionalWalkBounds.roundsBound n (n*(width+2)+1) width 2 n +
    n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1)+n+1

theorem binaryColumn_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (t : Fin n)
    (bounded : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (binaryColumn A w t).2 ≤ columnWork n width := by
  let E := ResidualSearch.Enumeration.fin n
  let cost := RationalEdgeThresholds.cost w
  let retained := BinaryFractionalWalkOracle.rounds E.vertices A cost t E.vertices
  have edgeFit (e : Fin n × Fin n) : BinaryRational.StoredBounded (cost e).1 width :=
    bounded e.1 e.2
  have stored := BinaryFractionalWalkBounds.rounds_stored E.vertices A cost edgeFit t E.vertices
  have vertices : E.vertices.length = n := by rw [E.length_eq_card,Fintype.card_fin]
  have run := BinaryFractionalWalkBounds.rounds_charge E.vertices A cost edgeFit
    (C:=2) (fun _ => le_rfl) t E.vertices E.vertices.length le_rfl
  have lookup s := BinaryFractionalWalkBounds.lookup_charge s retained.1 stored
  have len := BinaryFractionalWalkBounds.rounds_length E.vertices A cost t E.vertices
  rw [vertices] at run len
  have oneLookup (s : Fin n) :
      (BinaryFractionalWalkOracle.lookup s retained.1).2 ≤
        (n+1)*(2048*(n*(width+2)+2)^2+12)+1 := by
    have walked := lookup s
    rw [vertices] at walked
    exact walked.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
  have lookups :
      (∑ s : Fin n, (BinaryFractionalWalkOracle.lookup s retained.1).2) ≤
        n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1) := by
    exact (Finset.sum_le_sum fun s _ => oneLookup s).trans_eq (by simp)
  simpa only [binaryColumn,Vector.get_ofFn,columnWork,retained,E,cost] using
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add run lookups) n) 1

theorem binaryColumn_stored {n width : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n)
    (bounded : ∀ a b : Fin n, BinaryRational.StoredBounded ((w.get a).get b) width)
    {result : BinaryRational.Fraction} (returned : (binaryColumn A w t).1.get s = some result) :
    BinaryRational.StoredBounded result (n*(width+2)+1) := by
  let E := ResidualSearch.Enumeration.fin n
  let cost := RationalEdgeThresholds.cost w
  let retained := BinaryFractionalWalkOracle.rounds E.vertices A cost t E.vertices
  have edgeFit (e : Fin n × Fin n) : BinaryRational.StoredBounded (cost e).1 width :=
    bounded e.1 e.2
  have stored := BinaryFractionalWalkBounds.rounds_stored E.vertices A cost edgeFit t E.vertices
  have vertices : E.vertices.length = n := by rw [E.length_eq_card,Fintype.card_fin]
  have own := BinaryFractionalWalkBounds.lookup_stored s retained.1 stored
  rw [vertices] at own
  simp only [binaryColumn,Vector.get_map,Vector.get_ofFn] at returned
  obtain ⟨found,seen,rfl⟩ := Option.map_eq_some_iff.mp returned
  exact own found seen

def binaryTable {n : Nat} (A : Adjacency n) (w : Weights n) :
    Vector (Vector (Option BinaryRational.Fraction) n) n × Nat :=
  let columns := Vector.ofFn (binaryColumn A w)
  (columns.map Prod.fst,(∑ t : Fin n, (columns.get t).2)+n+1)

theorem binaryTable_value {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (((binaryTable A w).1.get t).get s).map (fun f => (BinaryRational.decode f).value) =
      RationalSparsestEdgeDistances.distance A w (s,t) := by
  simpa only [binaryTable,Vector.get_map,Vector.get_ofFn] using binaryColumn_value A w s t

theorem binaryTable_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (bounded : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (binaryTable A w).2 ≤ n*columnWork n width+n+1 := by
  have all : (∑ t : Fin n, (binaryColumn A w t).2) ≤ n*columnWork n width :=
    (Finset.sum_le_sum (fun t _ => binaryColumn_paid A w t bounded)).trans_eq (by simp)
  simpa only [binaryTable,Vector.get_ofFn] using Nat.add_le_add_right (Nat.add_le_add_right all n) 1

private def normalize {n : Nat} (column : Vector (Option BinaryRational.Fraction) n) :
    Vector (Option ℚ≥0) n × Nat :=
  let mapped := column.map fun f => f.map MeasuredBinaryRationalDecode.decode
  (mapped.map (·.map Prod.fst),
    (∑ s : Fin n, ((mapped.get s).map Prod.snd).getD 0)+n+1)

/-- Share the fixed-target search, then decode the reduced rational fields. -/
def measuredTable {n : Nat} (A : Adjacency n) (w : Weights n) :
    Vector (Vector (Option ℚ≥0) n) n × Nat :=
  let binary := binaryTable A w
  let columns := binary.1.map normalize
  (columns.map Prod.fst, binary.2+(∑ t : Fin n, (columns.get t).2)+n+1)

def table {n : Nat} (A : Adjacency n) (w : Weights n) :
    Vector (Vector (Option ℚ≥0) n) n := (measuredTable A w).1

theorem table_value {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    ((table A w).get t).get s = RationalSparsestEdgeDistances.distance A w (s,t) := by
  simpa only [table,measuredTable,normalize,Vector.get_map,Option.map_map,Function.comp_def,
    MeasuredBinaryRationalDecode.decode_value] using binaryTable_value A w s t

theorem measuredTable_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (bounded : ∀ a b : Fin n, BinaryRational.StoredBounded ((w.get a).get b) width) :
    (measuredTable A w).2 ≤
      n*columnWork n width+n+1+n*(n*MeasuredBinaryRationalDecode.budget (n*(width+2)+1)+n+1)+n+1 := by
  have all (t : Fin n) : (normalize ((binaryTable A w).1.get t)).2 ≤
      n*MeasuredBinaryRationalDecode.budget (n*(width+2)+1)+n+1 := by
    unfold normalize
    dsimp only
    simp only [Vector.get_map]
    apply Nat.add_le_add_right (Nat.add_le_add_right ?_ n) 1
    apply (Finset.sum_le_sum
      (g:=fun _ : Fin n => MeasuredBinaryRationalDecode.budget (n*(width+2)+1)) ?_).trans_eq (by simp)
    intro s _
    cases h : ((binaryTable A w).1.get t).get s with
    | none => simp only [Option.map_none,Option.getD_none]; exact Nat.zero_le _
    | some f =>
      have entry : (binaryColumn A w t).1.get s = some f := by
        simpa only [binaryTable,Vector.get_map,Vector.get_ofFn] using h
      simpa only [h,Option.map_some,Option.getD_some] using MeasuredBinaryRationalDecode.decode_paid
        (binaryColumn_stored A w s t bounded entry)
  have normalizations : (∑ t : Fin n, (normalize ((binaryTable A w).1.get t)).2) ≤
      n*(n*MeasuredBinaryRationalDecode.budget (n*(width+2)+1)+n+1) :=
    (Finset.sum_le_sum (fun t _ => all t)).trans_eq (by simp)

  simpa only [measuredTable,Vector.get_map] using Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (binaryTable_paid A w bounded) normalizations) n) 1

end DirectedFlowCutGap.CachedDistanceTable
