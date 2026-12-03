import DirectedFlowCutGap.ChargedSourceAssembly
import DirectedFlowCutGap.MeasuredBudgetRescaleEdgeFamily

namespace DirectedFlowCutGap.MeasuredRescaleWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open MeasuredBudgetRescaleEdgeFamily (Preparation Draw prepare prepareBudget drawPrepared)

private def lengthMatrix {n : ℕ} (D : EncodedEdgeInput.Input n) : Weights n :=
  Vector.ofFn fun s => Vector.ofFn fun t => D.costs[(finProdFinEquiv (s,t)).val]

private def frame {n : ℕ} (A : Adjacency n) (w : Weights n) : EncodedEdgeInput.Input n :=
  ⟨A, [], Vector.ofFn fun i =>
    let e := finProdFinEquiv.symm i
    w[e.1.val][e.2.val]⟩

private theorem lengthMatrix_frame {n : ℕ} (A : Adjacency n) (w : Weights n) :
    lengthMatrix (frame A w) = w := by
  ext s hs t ht
  simp only [lengthMatrix,frame,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

/-- The weak-decomposition sampler derives its demands from the lengths.
The checked graph frame stores lengths in the fraction field and reserves
the explicit-demand field for the empty list. -/
def encode {n : ℕ} (A : Adjacency n) (w : Weights n) : Bits :=
  EncodedEdgeInput.encode (frame A w)

def parse (source : Bits) : Option (Σ n, EncodedEdgeInput.Input n) :=
  (EncodedEdgeInput.parse source).filter (fun d => d.2.demands.isEmpty)

private theorem parse_encode {n : ℕ} (A : Adjacency n) (w : Weights n) :
    parse (encode A w) = some ⟨n, frame A w⟩ := by
  simp [parse, encode, EncodedEdgeInput.parse_encode, frame]

/-- Read adjacency and original lengths without preparing a particular sampler. -/
def unpack (source : Bits) : Option (Σ n, Adjacency n × Weights n) :=
  (parse source).map fun ⟨n,D⟩ => ⟨n,(D.adjacency,lengthMatrix D)⟩

theorem unpack_encode {n : ℕ} (A : Adjacency n) (w : Weights n) :
    unpack (encode A w) = some ⟨n,(A,w)⟩ := by
  rw [unpack,parse_encode]
  change some (⟨n,(A,lengthMatrix (frame A w))⟩ : Σ k, Adjacency k × Weights k) = _
  rw [lengthMatrix_frame]

theorem unpack_fields {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (unpacked : unpack source = some ⟨n,(A,w)⟩) :
    n ≤ source.length ∧ ∀ s t : Fin n, StoredBounded w[s.val][t.val] source.length := by
  unfold unpack at unpacked
  obtain ⟨frame,parsed,matched⟩ := Option.map_eq_some_iff.mp unpacked
  obtain ⟨m,D⟩ := frame
  have vertices : m = n := congrArg Sigma.fst matched
  subst n
  have fields : (D.adjacency,lengthMatrix D) = (A,w) := by
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using matched
  have raw : (ChargedSourceAssembly.edge source).1 = some ⟨m,D⟩ := by
    rw [ChargedSourceAssembly.edge_value]
    exact (Option.filter_eq_some_iff.mp parsed).1
  have width := ChargedSourceAssembly.edge_dimensions raw
  refine ⟨width.1,fun s t => ?_⟩
  have sameWeights : lengthMatrix D = w := congrArg Prod.snd fields
  rw [← sameWeights]
  simp only [lengthMatrix,Vector.getElem_ofFn,Fin.eta]
  exact width.2.2 _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem (finProdFinEquiv (s,t)).isLt))

structure Checked (n : ℕ) where
  adjacency : Adjacency n
  lengths : Weights n
  ready : Preparation n

private def prepareFrame {n : ℕ} (D : EncodedEdgeInput.Input n) : Checked n :=
  let w := lengthMatrix D
  ⟨D.adjacency,w,prepare D.adjacency w⟩

private def layoutWork (n : ℕ) : ℕ := 20*n*n+12*n+8

/-- Decode once and record the graph parser and original length-matrix work. -/
def unpackPaid (source : Bits) : Option (Σ n, Adjacency n × Weights n) × ℕ :=
  let decoded := ChargedSourceAssembly.edge source
  match decoded.1 with
  | none => (none,decoded.2+3)
  | some ⟨n,D⟩ =>
    if D.demands.isEmpty then (some ⟨n,(D.adjacency,lengthMatrix D)⟩,decoded.2+layoutWork n)
    else (none,decoded.2+5)

structure RetainedLengths (n : Nat) where
  adjacency : Adjacency n
  matrix : Weights n
  flat : Vector BinaryRational.Fraction (n*n)
  flat_eq : matrix.flatten = flat

private theorem lengthMatrix_flatten {n : Nat} (D : EncodedEdgeInput.Input n) :
    (lengthMatrix D).flatten = D.costs := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_flatten]
  simp only [lengthMatrix,Vector.getElem_ofFn]
  have coordinate : (⟨i / n, by
        rwa [Nat.div_lt_iff_lt_mul (Nat.pos_of_lt_mul_left hi)]⟩,
      ⟨i % n, Nat.mod_lt _ (Nat.pos_of_lt_mul_left hi)⟩) = finProdFinEquiv.symm ⟨i,hi⟩ := rfl
  exact congrArg D.costs.get ((congrArg finProdFinEquiv coordinate).trans
    (Equiv.apply_symm_apply finProdFinEquiv ⟨i,hi⟩))

private def readRows {α : Type} (width : Nat) :
    (count : Nat) → (words : List α) → words.length = count*width →
      { rows : List (Vector α width) // rows.length = count ∧ (rows.map Vector.toList).flatten = words }
  | 0, words, size =>
    ⟨[],rfl,(List.eq_nil_of_length_eq_zero (by simpa using size)).symm⟩
  | count+1, words, size =>
    let split := words.splitAt width
    have rowLength : split.1.length = width := by
      have enough : width ≤ words.length := by rw [size,Nat.succ_mul]; omega
      simp [split,Nat.min_eq_left enough]
    have suffix : split.2.length = count*width := by simp [split,size,Nat.succ_mul]
    let row : Vector α width := ⟨split.1.toArray,by simpa using rowLength⟩
    let rest := readRows width count split.2 suffix
    ⟨row::rest.1,by simp only [List.length_cons,rest.2.1],by
      simp only [List.map_cons,List.flatten_cons,rest.2.2]
      simp [row,split,Vector.toList]⟩

private def reshape {α : Type} (rows width : Nat) (input : Vector α (rows*width)) : Vector (Vector α width) rows :=
  let result := readRows width rows input.toList (by simp)
  ⟨result.1.toArray,by simpa using result.2.1⟩

private theorem reshape_flatten {α : Type} (rows width : Nat) (input : Vector α (rows*width)) :
    (reshape rows width input).flatten = input := by
  let result := readRows width rows input.toList (by simp)
  have ordered := result.2.2
  change (result.1.map fun row => row.toArray.toList).flatten = input.toArray.toList at ordered
  rw [← Vector.toList_inj]
  change (Vector.flatten ⟨result.1.toArray,_⟩).toList = input.toList
  simpa only [Vector.flatten_mk,Vector.toList,Array.toList_flatten,Array.toList_map,List.map_map,
    List.toList_toArray,Function.comp_def] using ordered

private theorem reshape_lengthMatrix {n : Nat} (D : EncodedEdgeInput.Input n) :
    reshape n n D.costs = lengthMatrix D := by
  apply Vector.eq_iff_flatten_eq.mpr
  rw [reshape_flatten,lengthMatrix_flatten]

/-- Return the original row-major lengths along with the typed matrix.
The validated fields and graph parser charge are those of `unpackPaid`. -/
def unpackRetainedLengthsPaid (source : Bits) : Option (Σ n, RetainedLengths n) × Nat :=
  let decoded := ChargedSourceAssembly.edge source
  match decoded.1 with
  | none => (none,decoded.2+3)
  | some ⟨n,D⟩ =>
    if D.demands.isEmpty then
      let matrix := reshape n n D.costs
      (some ⟨n,⟨D.adjacency,matrix,D.costs,reshape_flatten n n D.costs⟩⟩,decoded.2+layoutWork n)
    else (none,decoded.2+5)

theorem unpackRetainedLengthsPaid_refines (source : Bits) :
    ((unpackRetainedLengthsPaid source).1.map (fun ⟨n,data⟩ => ⟨n,data.adjacency,data.matrix⟩),
      (unpackRetainedLengthsPaid source).2) = unpackPaid source := by
  unfold unpackRetainedLengthsPaid unpackPaid
  dsimp only
  cases (ChargedSourceAssembly.edge source).1 with
  | none => rfl
  | some frame =>
    obtain ⟨n,D⟩ := frame
    dsimp only
    split
    · simp only [Option.map_some,reshape_lengthMatrix]
    · rfl

theorem unpackPaid_value (source : Bits) : (unpackPaid source).1 = unpack source := by
  unfold unpackPaid unpack parse
  rw [← ChargedSourceAssembly.edge_value]
  dsimp only
  cases (ChargedSourceAssembly.edge source).1 with
  | none => rfl
  | some frame =>
    obtain ⟨n,D⟩ := frame
    by_cases empty : D.demands.isEmpty = true <;> simp [Option.filter,empty]

def unpackBudget (n width : ℕ) : ℕ := ChargedSourceAssembly.parseBudget width+layoutWork n+5

theorem unpackPaid_paid (source : Bits) : (unpackPaid source).2 ≤
    unpackBudget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length := by
  have parser := ChargedSourceAssembly.edge_paid source
  unfold unpackPaid
  dsimp only
  cases (ChargedSourceAssembly.edge source).1 with
  | none =>
    change (ChargedSourceAssembly.edge source).2+3 ≤ unpackBudget 0 source.length
    unfold unpackBudget
    omega
  | some frame =>
    obtain ⟨n,D⟩ := frame
    dsimp only
    by_cases empty : D.demands.isEmpty = true
    · rw [ite_eq_left empty]
      change (ChargedSourceAssembly.edge source).2+layoutWork n ≤ unpackBudget n source.length
      unfold unpackBudget
      omega
    · rw [ite_eq_right empty]
      change (ChargedSourceAssembly.edge source).2+5 ≤ unpackBudget 0 source.length
      unfold unpackBudget
      omega

def sourceBudget (n width : ℕ) : ℕ :=
  ChargedSourceAssembly.parseBudget width + prepareBudget n width + layoutWork n

/-- Record parsing and preparation work before the exhaustive family phase. -/
def check (source : Bits) : Option (Σ n, Checked n) × ℕ :=
  let decoded := ChargedSourceAssembly.edge source
  match decoded.1 with
  | none => (none,decoded.2+3)
  | some ⟨n,D⟩ =>
    if D.demands.isEmpty then
      let ch := prepareFrame D
      (some ⟨n,ch⟩,decoded.2+ch.ready.work+layoutWork n)
    else (none,decoded.2+5)

theorem check_value (source : Bits) :
    (check source).1 = (parse source).map (fun ⟨n,D⟩ => ⟨n,prepareFrame D⟩) := by
  unfold check parse
  rw [← ChargedSourceAssembly.edge_value]
  dsimp only
  cases (ChargedSourceAssembly.edge source).1 with
  | none => rfl
  | some d =>
    rcases d with ⟨n,D⟩
    by_cases h : D.demands.isEmpty = true <;> simp [Option.filter,h]

theorem check_valid_paid {source : Bits} {n : ℕ} {D : EncodedEdgeInput.Input n}
    (parsed : parse source = some ⟨n,D⟩) :
    n ≤ source.length ∧ (check source).2 ≤ sourceBudget n source.length := by
  have raw : (ChargedSourceAssembly.edge source).1 = some ⟨n,D⟩ := by
    rw [ChargedSourceAssembly.edge_value]
    exact Option.filter_eq_some_iff.mp parsed |>.1
  have h : D.demands.isEmpty = true := Option.filter_eq_some_iff.mp parsed |>.2
  have sizes := ChargedSourceAssembly.edge_dimensions raw
  refine ⟨sizes.1,?_⟩
  have fits (s t : Fin n) : StoredBounded (lengthMatrix D)[s.val][t.val] source.length := by
    simp only [lengthMatrix,Vector.getElem_ofFn,Fin.eta]
    exact sizes.2.2 _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem (finProdFinEquiv (s,t)).isLt))
  have phase := MeasuredBudgetRescaleEdgeFamily.prepare_paid D.adjacency (lengthMatrix D) source.length fits
  have charged := ChargedSourceAssembly.edge_paid source
  unfold check sourceBudget
  dsimp only
  rw [raw]
  simp only [h,ite_true,prepareFrame]
  omega

theorem check_invalid_paid {source : Bits} (parsed : parse source = none) :
    (check source).2 ≤ ChargedSourceAssembly.parseBudget source.length + 5 := by
  have charged := ChargedSourceAssembly.edge_paid source
  unfold parse at parsed
  rw [← ChargedSourceAssembly.edge_value] at parsed
  unfold check
  dsimp only
  cases hd : (ChargedSourceAssembly.edge source).1 with
  | none =>
    dsimp only
    omega
  | some d =>
    rcases d with ⟨n,D⟩
    have h : ¬ D.demands.isEmpty = true := by
      intro empty
      simp [hd,Option.filter,empty] at parsed
    dsimp only
    rw [ite_eq_right h]
    dsimp only
    omega

/-- The outer option is the checked graph frame. The inner options record
the exact result of the literal-tape sampler. The numeric component counts
the deterministic preparation prefix. -/
def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) × ℕ :=
  let frame := check source
  (frame.1.map (fun ⟨n,ch⟩ => ⟨n,drawPrepared ch.adjacency ch.lengths ch.ready trials tape⟩),frame.2)

theorem draw_value (source : Bits) (trials : ℕ) (tape : Bits) :
    (draw source trials tape).1 = (parse source).map (fun ⟨n,D⟩ =>
      ⟨n,RationalBudgetedRescaleEdgeFamily.draw D.adjacency (lengthMatrix D) trials tape⟩) := by
  simp only [draw,check_value,Option.map_map]
  congr 1
  funext d
  rcases d with ⟨n,D⟩
  exact congrArg (fun v : Draw n => (⟨n,v⟩ : Σ k, Draw k))
    (MeasuredBudgetRescaleEdgeFamily.draw_reference D.adjacency (lengthMatrix D) trials tape)

theorem draw_encode {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) :
    (draw (encode A w) trials tape).1 = some ⟨n,RationalBudgetedRescaleEdgeFamily.draw A w trials tape⟩ := by
  rw [draw_value,parse_encode]
  change some (⟨n,RationalBudgetedRescaleEdgeFamily.draw A (lengthMatrix (frame A w)) trials tape⟩ : Σ k, Draw k) = _
  rw [lengthMatrix_frame]

theorem draw_encode_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) :
    n ≤ (encode A w).length ∧ (draw (encode A w) trials tape).2 ≤ sourceBudget n (encode A w).length :=
  check_valid_paid (parse_encode A w)

theorem draw_invalid {source : Bits} (h : parse source = none) (trials : ℕ) (tape : Bits) :
    draw source trials tape = (none,(check source).2) := by
  apply Prod.ext
  · simp [draw_value,h]
  · rfl

end DirectedFlowCutGap.MeasuredRescaleWire
