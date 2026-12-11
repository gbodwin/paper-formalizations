import DirectedFlowCutGap.CycleRealMassTable
import DirectedFlowCutGap.CycleRationalMassTable
import DirectedFlowCutGap.RationalFeasibilityPruned
import DirectedFlowCutGap.RationalWeightedCycleWire
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact finite LP for cardinality classes of directed cycle cuts. -/
namespace DirectedFlowCutGap.CycleCardinalityLP

open scoped BigOperators NNReal NNRat
open UniformCycleEdgeFactor (cycle arc)
open RationalFourierMotzkin (Row Satisfies)

def dimension (n : ℕ) : ℕ := (n+1)*n+(n+1)

private def coordinates (n : ℕ) :
    (Fin (n+1) ⊕ (Fin (n+1) × Fin n)) ≃ Fin (dimension n) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)

private def sizeIdx {n : ℕ} (k : Fin (n+1)) : Fin (dimension n) :=
  coordinates n (.inl k)

private def entryIdx {n : ℕ} (k : Fin (n+1)) (i : Fin n) : Fin (dimension n) :=
  coordinates n (.inr (k,i))

private def sizeVal {K : Type*} {n : ℕ} (x : Fin (dimension n) → K) (k : Fin (n+1)) : K :=
  x (sizeIdx k)

private def entryVal {K : Type*} {n : ℕ} (x : Fin (dimension n) → K) (k : Fin (n+1)) (i : Fin n) : K :=
  x (entryIdx k i)

private def pack {K : Type*} {n : ℕ} (size : Fin (n+1) → K) (entry : Fin (n+1) → Fin n → K)
    (j : Fin (dimension n)) : K :=
  ((coordinates n).symm j).elim size (fun e => entry e.1 e.2)

private theorem pack_size {K : Type*} {n : ℕ} (size : Fin (n+1) → K) (entry : Fin (n+1) → Fin n → K)
    (k : Fin (n+1)) : sizeVal (pack size entry) k = size k := by simp [sizeVal,pack,sizeIdx]

private theorem pack_entry {K : Type*} {n : ℕ} (size : Fin (n+1) → K) (entry : Fin (n+1) → Fin n → K)
    (k : Fin (n+1)) (i : Fin n) : entryVal (pack size entry) k i = entry k i := by
  simp [entryVal,pack,entryIdx]

private def coefficient {m : ℕ} (j : Fin m) (entry : Fin m × ℚ) : ℚ :=
  if j=entry.1 then entry.2 else 0

private def row {m : ℕ} (constant : ℚ) (terms : List (Fin m × ℚ)) : Row m :=
  ⟨fun j => (terms.map (coefficient j)).sum,constant⟩

private theorem eval_row {K : Type*} [Field K] [CharZero K] {m : ℕ} (constant : ℚ)
    (terms : List (Fin m × ℚ)) (x : Fin m → K) :
    (row constant terms).eval x = (constant : K)+(terms.map (fun e => (e.2 : K)*x e.1)).sum := by
  unfold row Row.eval
  congr 1
  induction terms with
  | nil => simp
  | cons first later ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,add_mul,Finset.sum_add_distrib,ih]
    congr 1
    simp only [coefficient,apply_ite (fun q : ℚ => (q : K)),Rat.cast_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]

inductive Clause (n : ℕ) where
  | sizeLower (k : Fin (n+1))
  | entryLower (k : Fin (n+1)) (i : Fin n)
  | entryUpper (k : Fin (n+1)) (i : Fin n)
  | normalize (positive : Bool)
  | total (k : Fin (n+1)) (positive : Bool)
  | interval (k : Fin (n+1)) (s l : Fin n)
  | cap (i : Fin n)

private def clauses (n : ℕ) : List (Clause n) :=
  [ .normalize true, .normalize false ] ++
  ((List.finRange (n+1)).flatMap fun k =>
    [.sizeLower k,.total k true,.total k false] ++
    ((List.finRange n).flatMap fun i => [.entryLower k i,.entryUpper k i]) ++
    ((List.finRange n).flatMap fun s => (List.finRange n).map (.interval k s))) ++
  ((List.finRange n).map .cap)

private theorem mem_clauses {n : ℕ} (c : Clause n) : c ∈ clauses n := by
  cases c with
  | normalize positive => cases positive <;> simp [clauses]
  | total k positive => cases positive <;> simp [clauses]
  | sizeLower k => simp [clauses]
  | entryLower k i => simp [clauses]
  | entryUpper k i => simp [clauses]
  | interval k s l => simp [clauses]
  | cap i => simp [clauses]

private def sign (positive : Bool) : ℚ := if positive then 1 else -1

private def demanded {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) (s l : Fin n) : Bool :=
  decide (1 ≤ ∑ j ∈ Finset.range l.val, q (Fin.ofNat n (s.val+j)))

private def build {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) (factor : ℕ) : Clause n → Row (dimension n)
  | .sizeLower k => row 0 [(sizeIdx k,1)]
  | .entryLower k i => row 0 [(entryIdx k i,1)]
  | .entryUpper k i => row 0 [(sizeIdx k,1),(entryIdx k i,-1)]
  | .normalize positive =>
    row (-sign positive) ((List.finRange (n+1)).map fun k => (sizeIdx k,sign positive))
  | .total k positive =>
    row 0 ((sizeIdx k,-sign positive*(k.val : ℚ)) ::
      (List.finRange n).map fun i => (entryIdx k i,sign positive))
  | .interval k s l =>
    if demanded q s l then
      row 0 ((sizeIdx k,-1) ::
        (List.range l.val).map fun j => (entryIdx k (Fin.ofNat n (s.val+j)),1))
    else row 0 []
  | .cap i =>
    row ((factor : ℚ)*(q i : ℚ)) ((List.finRange (n+1)).map fun k => (entryIdx k i,-1))

def rows {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) (factor : ℕ) : List (Row (dimension n)) :=
  (clauses n).map (build q factor)

theorem row_count {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) (factor : ℕ) :
    (rows q factor).length = 2+(n+1)*(3+2*n+n*n)+n := by
  simp [rows,clauses,List.length_flatMap,List.map_map,Function.comp_def,List.map_const',
    List.sum_replicate,Nat.mul_comm]
  rw [show n*2+n*n+1+1+1 = 3+n*2+n*n by omega]
  omega

structure Fields {K : Type*} [Field K] [Preorder K] {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0)
    (factor : ℕ) (x : Fin (dimension n) → K) : Prop where
  sizeLower : ∀ k, 0 ≤ sizeVal x k
  entryLower : ∀ k i, 0 ≤ entryVal x k i
  entryUpper : ∀ k i, entryVal x k i ≤ sizeVal x k
  normalize : (∑ k, sizeVal x k) = 1
  total : ∀ k, (∑ i, entryVal x k i) = (k.val : K)*sizeVal x k
  interval : ∀ k s l, demanded q s l = true →
    sizeVal x k ≤ ∑ j ∈ Finset.range l.val, entryVal x k (Fin.ofNat n (s.val+j))
  cap : ∀ i, (∑ k, entryVal x k i) ≤ (factor : K)*((q i : ℚ) : K)

section Evaluation
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} [NeZero n]
variable (q : Fin n → ℚ≥0) (factor : ℕ) (x : Fin (dimension n) → K)

private theorem size_eval (k : Fin (n+1)) :
    (build q factor (.sizeLower k)).eval x = sizeVal x k := by simp [build,eval_row,sizeVal]

private theorem entry_eval (k : Fin (n+1)) (i : Fin n) :
    (build q factor (.entryLower k i)).eval x = entryVal x k i := by simp [build,eval_row,entryVal]

private theorem upper_eval (k : Fin (n+1)) (i : Fin n) :
    (build q factor (.entryUpper k i)).eval x = sizeVal x k - entryVal x k i := by
  simp [build,eval_row,sizeVal,entryVal,sub_eq_add_neg]

private theorem normalize_eval (positive : Bool) :
    (build q factor (.normalize positive)).eval x = (sign positive : K)*((∑ k, sizeVal x k)-1) := by
  simp only [build,eval_row,List.map_map,Function.comp_def,Rat.cast_neg,sizeVal]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,← Finset.mul_sum]
  ring

private theorem total_eval (k : Fin (n+1)) (positive : Bool) :
    (build q factor (.total k positive)).eval x =
      (sign positive : K)*((∑ i, entryVal x k i)-(k.val : K)*sizeVal x k) := by
  simp only [build,eval_row,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,Rat.cast_zero,
    Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast,zero_add,sizeVal,entryVal]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,← Finset.mul_sum]
  ring

private theorem interval_eval (k : Fin (n+1)) (s l : Fin n) (active : demanded q s l = true) :
    (build q factor (.interval k s l)).eval x =
      (∑ j ∈ Finset.range l.val, entryVal x k (Fin.ofNat n (s.val+j))) - sizeVal x k := by
  simp only [build,active,ite_true,eval_row,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,Rat.cast_zero,Rat.cast_neg,Rat.cast_one,one_mul,zero_add,neg_mul,sizeVal,entryVal]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp [sub_eq_add_neg,add_comm]

private theorem cap_eval (i : Fin n) :
    (build q factor (.cap i)).eval x = (factor : K)*((q i : ℚ) : K) - ∑ k, entryVal x k i := by
  simp only [build,eval_row,List.map_map,Function.comp_def,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_neg,Rat.cast_one,neg_mul,one_mul,entryVal]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem satisfies_iff : Satisfies (rows q factor) x ↔ Fields q factor x := by
  have all : Satisfies (rows q factor) x ↔ ∀ c, 0 ≤ (build q factor c).eval x := by
    constructor
    · intro holds c
      exact holds _ (List.mem_map.mpr ⟨c,mem_clauses c,rfl⟩)
    · intro holds r comes
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp comes
      exact holds c
  rw [all]
  constructor
  · intro allRows
    refine ⟨fun k => ?_,fun k i => ?_,fun k i => ?_,?_,fun k => ?_,fun k s l active => ?_,fun i => ?_⟩
    · simpa only [size_eval] using allRows (.sizeLower k)
    · simpa only [entry_eval] using allRows (.entryLower k i)
    · simpa only [upper_eval,sub_nonneg] using allRows (.entryUpper k i)
    · have lo := allRows (.normalize true)
      have hi := allRows (.normalize false)
      simp [normalize_eval,sign] at lo hi
      exact le_antisymm (by linarith only [hi]) lo
    · have lo := allRows (.total k true)
      have hi := allRows (.total k false)
      simp [total_eval,sign] at lo hi
      exact le_antisymm (by linarith only [hi]) lo
    · simpa only [interval_eval q factor x k s l active,sub_nonneg] using allRows (.interval k s l)
    · simpa only [cap_eval,sub_nonneg] using allRows (.cap i)
  · intro fields c
    cases c with
    | sizeLower k => simpa only [size_eval] using fields.sizeLower k
    | entryLower k i => simpa only [entry_eval] using fields.entryLower k i
    | entryUpper k i => simpa only [upper_eval,sub_nonneg] using fields.entryUpper k i
    | normalize positive => simp [normalize_eval,fields.normalize]
    | total k positive => simp [total_eval,fields.total]
    | interval k s l =>
      by_cases active : demanded q s l = true
      · simpa only [interval_eval q factor x k s l active,sub_nonneg] using fields.interval k s l active
      · simp [build,active,eval_row]
    | cap i => simpa only [cap_eval,sub_nonneg] using fields.cap i
end Evaluation

private theorem demanded_iff {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0)
    (w : Fin n × Fin n → ℝ≥0) (agrees : ∀ i, (q i : ℝ≥0) = w (arc i)) (s l : Fin n) :
    demanded q s l = true ↔ 1 ≤ (PeriodicCycleEdgeFactor.demandPath l.isLt s).edgeWeight w := by
  have value : ((∑ j ∈ Finset.range l.val, q (Fin.ofNat n (s.val+j)) : ℚ≥0) : ℝ≥0) =
      (PeriodicCycleEdgeFactor.demandPath l.isLt s).edgeWeight w := by
    rw [CycleIntervalDemand.path_weight_eq]
    simp only [NNRat.cast_sum,agrees]
    rfl
  rw [demanded,decide_eq_true_eq,← value]
  exact_mod_cast Iff.rfl

private theorem weight_cast_real {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0)
    (w : Fin n × Fin n → ℝ≥0) (agrees : ∀ i, (q i : ℝ≥0) = w (arc i)) (i : Fin n) :
    ((q i : ℚ) : ℝ) = (w (arc i) : ℝ) := by
  rw [← agrees i]
  exact map_nnratCast (Rat.castHom ℝ) (q i)

def admits {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) (factor : ℕ) : Bool :=
  RationalFeasibilityPruned.feasible (dimension n) (rows q factor)

theorem admits_iff {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0)
    (w : Fin n × Fin n → ℝ≥0) (agrees : ∀ i, (q i : ℝ≥0) = w (arc i)) (factor : ℕ) :
    admits q factor = true ↔ HasEdgeRoundingFactor (cycle n) w (factor : ℝ) := by
  unfold admits
  rw [RationalFeasibilityPruned.feasible_eq]
  constructor
  · intro yes
    obtain ⟨x,solution⟩ := Option.isSome_iff_exists.mp yes
    have fields := (satisfies_iff q factor x).mp (RationalFourierMotzkin.solve_sound _ _ solution)
    have T : CycleRationalMassTable.RationalTable n w factor := {
      size := sizeVal x
      entry := entryVal x
      size_nonnegative := fields.sizeLower
      normalized := fields.normalize
      lower := fields.entryLower
      upper := fields.entryUpper
      totals := fields.total
      intervals k s length short active := fields.interval k s ⟨length,short⟩
        ((demanded_iff q w agrees s ⟨length,short⟩).mpr active)
      caps i := by
        have keep := Rat.cast_le (K := ℝ).mpr (fields.cap i)
        simpa [weight_cast_real q w agrees i] using keep }
    exact T.edge_rounding
  · intro rounding
    obtain ⟨T⟩ := CycleRealMassTable.of_rounding rounding
    let x := pack T.size T.entry
    have fields : Fields q factor x := {
      sizeLower k := by simpa [x,pack_size] using T.size_nonnegative k
      entryLower k i := by simpa [x,pack_entry] using T.lower k i
      entryUpper k i := by simpa [x,pack_size,pack_entry] using T.upper k i
      normalize := by simpa [x,pack_size] using T.normalized
      total k := by simpa [x,pack_size,pack_entry] using T.totals k
      interval k s l active := by
        simpa [x,pack_size,pack_entry] using T.intervals k s l.val l.isLt
          ((demanded_iff q w agrees s l).mp active)
      cap i := by simpa [x,pack_entry,weight_cast_real q w agrees i] using T.caps i }
    exact RationalFourierMotzkin.solve_complete _ x ((satisfies_iff q factor x).mpr fields)

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalWeightedCycleWire (ordered ordered_graph arcWeights)

private def least {n : ℕ} [NeZero n] (q : Fin n → ℚ≥0) : ℕ :=
  (((List.range (n+1)).filter (admits q)).min?).getD n

private theorem least_eq {n : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n) (shape : graph A = cycle n) :
    least (arcWeights w) = RationalInstanceEdgeFactor.least A w := by
  let q := arcWeights w
  have agrees (i : Fin n) : (q i : ℝ≥0) = weights w (arc i) := rfl
  let m := RationalInstanceEdgeFactor.least A w
  have valid (k : ℕ) : admits q k = true ↔ HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ) := by
    rw [shape]
    exact admits_iff q _ agrees k
  have upper : m ≤ n :=
    (RationalInstanceEdgeFactor.least_le_original_factor A w).trans
      ((ExactFlowCutGap.efg_le_path_length n _).trans (Nat.sub_le ..))
  have accepted : m ∈ (List.range (n+1)).filter (admits q) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le upper),
      (valid m).mpr (RationalInstanceEdgeFactor.least_valid A w)⟩
  unfold least
  change (((List.range (n+1)).filter (admits q)).min?).getD n = m
  cases minimum : ((List.range (n+1)).filter (admits q)).min? with
  | none => exact (List.not_mem_nil ((List.min?_eq_none_iff.mp minimum) ▸ accepted)).elim
  | some k =>
    change k = m
    obtain ⟨inside,small⟩ := List.min?_eq_some_iff.mp minimum
    exact le_antisymm (small m accepted) (RationalInstanceEdgeFactor.least_le_of_factor A w k
      ((valid k).mp (List.mem_filter.mp inside).2))

/-- The least integer factor on a recognized ordered cycle. The exact
elimination solver can have superpolynomial running time. -/
def evaluate : (n : ℕ) → Adjacency n → Weights n → Option ℕ
  | 0,_,_ => none
  | _n+1,A,w => if ordered A then some (least (arcWeights w)) else none

theorem evaluate_exact {n : ℕ} [NeZero n] (A : Adjacency n) (w : Weights n) (shape : ordered A = true) :
    evaluate n A w = some (RationalInstanceEdgeFactor.least A w) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => simp [evaluate,shape,least_eq A w (ordered_graph shape)]

def evaluateSource (source : BinaryArithmetic.Bits) : Option ℕ :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ => evaluate n A w

theorem evaluateSource_exact {source : BinaryArithmetic.Bits} {n : ℕ} [NeZero n]
    {A : Adjacency n} {w : Weights n} (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (shape : ordered A = true) :
    evaluateSource source = some (RationalInstanceEdgeFactor.least A w) := by
  simp [evaluateSource,parsed,evaluate_exact A w shape]

end DirectedFlowCutGap.CycleCardinalityLP
