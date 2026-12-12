import DirectedFlowCutGap.RefutationTreeWire
import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.ChargedSourceTables
import DirectedFlowCutGap.RationalLeastFactorBuild

open scoped NNRat

/-! Literal upper and lower certificates for a decoded original rational graph. -/
namespace DirectedFlowCutGap.LeastFactorCertificateWire

open BinaryArithmetic (Bits value value_bits)
open BinaryRational (Fraction)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open EdgeFactorRefutation (Proof)
open EncodedVertexInput (Table readTables_prefix
  readMatrixRow readMatrixRow_fields readFraction readFraction_fields mapM_encoded)

structure Packet (n : Nat) where
  factor : Nat
  upper : List (Vector Bool (n*n) × Fraction)
  prices : Vector Fraction (n*n)
  tree : Proof n

private def maskRows {n : Nat} (p : Packet n) : Table :=
  p.upper.map fun entry => (entry.1.toList,[])

private def massRows {n : Nat} (p : Packet n) : Table :=
  p.upper.map fun entry => (entry.2.num,entry.2.den)

def encode {n : Nat} (p : Packet n) : Bits :=
  PackingSourceInput.encode ((p.factor.bits,[]) :: maskRows p) (massRows p)
    (SourcePacking.capacityFields p.prices) ++
    RefutationTreeWire.encode p.tree

private def assemble {n : Nat} (factor : Nat) (masks masses prices : Table) (tree : Proof n) :
    Option (Packet n) := do
  let cuts ← masks.mapM (readMatrixRow (n*n))
  let weights ← masses.mapM readFraction
  let priceList ← prices.mapM readFraction
  if fits : priceList.length = n*n ∧ cuts.length = weights.length then
    some ⟨factor,cuts.zip weights,⟨priceList.toArray,by simpa using fits.1⟩,tree⟩
  else none

def parseRecorded {n : Nat} (source : Bits) : Option (Packet n × Bits) × Nat :=
  let tables := ChargedSourceTables.tables source
  let decoded := do
    let (headerAndMasks,masses,prices,afterPrices) ← tables.1
    let (level,[]) :: masks := headerAndMasks | none
    let (tree,suffix) ← RefutationTreeWire.parse afterPrices
    let packet ← assemble (value level) masks masses prices tree
    pure (packet,suffix)
  (decoded,tables.2)

def parse {n : Nat} (source : Bits) : Option (Packet n × Bits) :=
  (parseRecorded source).1

theorem parseRecorded_tables_paid {n : Nat} (source : Bits) :
    (parseRecorded (n := n) source).2 ≤ 35*source.length+34 :=
  ChargedSourceTables.tables_paid source

private theorem zip_projections {C R : Type} (xs : List (C × R)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp [ih]

private theorem assemble_fields {n : Nat} (p : Packet n) :
    assemble p.factor (maskRows p) (massRows p) (SourcePacking.capacityFields p.prices) p.tree = some p := by
  have masks : (maskRows p).mapM (readMatrixRow (n*n)) = some (p.upper.map Prod.fst) := by
    simpa only [maskRows,List.map_map,Function.comp_def] using
      mapM_encoded (fun row : Vector Bool (n*n) => (row.toList,[]))
        (readMatrixRow (n*n)) (p.upper.map Prod.fst) readMatrixRow_fields
  have masses : (massRows p).mapM readFraction = some (p.upper.map Prod.snd) := by
    simpa only [massRows,List.map_map,Function.comp_def] using
      mapM_encoded (fun q : Fraction => (q.num,q.den)) readFraction
        (p.upper.map Prod.snd) readFraction_fields
  have prices : (SourcePacking.capacityFields p.prices).mapM readFraction = some p.prices.toList :=
    mapM_encoded (fun q : Fraction => (q.num,q.den)) readFraction p.prices.toList readFraction_fields
  simp [assemble,masks,masses,prices,zip_projections]
  cases p with
  | mk factor upper storedPrices tree =>
    cases storedPrices
    simp

theorem parse_prefix {n : Nat} (p : Packet n) (suffix : Bits) :
    parse (encode p ++ suffix) = some (p,suffix) := by
  simp [parse,parseRecorded,encode,List.append_assoc,ChargedSourceTables.tables_value,
    readTables_prefix,value_bits,RefutationTreeWire.parse_prefix,assemble_fields]

def cutOfMask {n : Nat} (mask : Vector Bool (n*n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => mask[(finProdFinEquiv e).val]

def verify {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) : Bool × Nat :=
  MeasuredFactorRefutation.checkLeast A w p.factor
    (fun i => cutOfMask (p.upper.get i).1) (fun i => (p.upper.get i).2)
    (fun e => p.prices[(finProdFinEquiv e).val]) p.tree

theorem verify_sound {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n)
    (accepted : (verify A w p).1 = true) : RationalInstanceEdgeFactor.least A w = p.factor :=
  MeasuredFactorRefutation.checkLeast_sound A w p.factor _ _ _ p.tree accepted

abbrev Outcome := Nat × (Bool × Nat) × Bits

/-- Parse the graph and certificate, recording graph decoding and certificate table framing. -/
def runRecorded (graphSource certificateSource : Bits) : Option Outcome × Nat :=
  let graph := MeasuredRescaleWire.unpackPaid graphSource
  match graph.1 with
  | none => (none,graph.2)
  | some ⟨n,A,w⟩ =>
    let certificate := parseRecorded (n := n) certificateSource
    (certificate.1.map fun (p,suffix) => (p.factor,verify A w p,suffix),graph.2+certificate.2)

def run (graphSource certificateSource : Bits) : Option Outcome :=
  (runRecorded graphSource certificateSource).1

private theorem run_value (graphSource certificateSource : Bits) :
    run graphSource certificateSource = (do
      let ⟨n,A,w⟩ ← MeasuredRescaleWire.unpack graphSource
      let (packet,suffix) ← parse (n := n) certificateSource
      pure (packet.factor,verify A w packet,suffix)) := by
  rw [← MeasuredRescaleWire.unpackPaid_value]
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp [run,runRecorded,found]
  | some info =>
    obtain ⟨n,A,w⟩ := info
    cases got : (parseRecorded (n := n) certificateSource).1 with
    | none => simp [run,runRecorded,found,parse,got]
    | some packet =>
      obtain ⟨p,suffix⟩ := packet
      simp [run,runRecorded,found,parse,got]

theorem runRecorded_framing_paid (graphSource certificateSource : Bits) :
    (runRecorded graphSource certificateSource).2 ≤
      (MeasuredRescaleWire.unpackPaid graphSource).2 + (35*certificateSource.length+34) := by
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp [runRecorded,found]
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    simpa only [runRecorded,found] using
      Nat.add_le_add_left (parseRecorded_tables_paid (n := n) certificateSource)
        (MeasuredRescaleWire.unpackPaid graphSource).2

theorem run_encode {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (suffix : Bits) :
    run (MeasuredRescaleWire.encode A w) (encode p ++ suffix) = some (p.factor,verify A w p,suffix) := by
  rw [run_value,MeasuredRescaleWire.unpack_encode]
  change (parse (encode p ++ suffix)).bind _ = _
  rw [parse_prefix]
  rfl

theorem run_accepted {graphSource certificateSource suffix : Bits} {n factor fee : Nat}
    {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩)
    (accepted : run graphSource certificateSource = some (factor,(true,fee),suffix)) :
    RationalInstanceEdgeFactor.least A w = factor ∧
      ∃ p : Packet n, parse certificateSource = some (p,suffix) ∧ p.factor = factor := by
  rw [run_value,decoded] at accepted
  change (parse (n := n) certificateSource).bind _ = _ at accepted
  obtain ⟨⟨p,rest⟩,parsed,found⟩ := Option.bind_eq_some_iff.mp accepted
  change some (p.factor,verify A w p,rest) = some (factor,(true,fee),suffix) at found
  obtain ⟨level,tail⟩ := Prod.mk.inj (Option.some.inj found)
  obtain ⟨equal,rfl⟩ := Prod.mk.inj tail
  exact ⟨(verify_sound A w p (congrArg Prod.fst equal)).trans level,⟨p,parsed,level⟩⟩

private theorem assemble_tree {n factor : Nat} {masks masses prices : Table}
    {tree : Proof n} {p : Packet n} (read : assemble factor masks masses prices tree = some p) :
    p.tree = tree := by
  unfold assemble at read
  obtain ⟨cuts,_,readMass⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨weights,_,readPrice⟩ := Option.bind_eq_some_iff.mp readMass
  obtain ⟨prices,_,found⟩ := Option.bind_eq_some_iff.mp readPrice
  split at found
  · exact congrArg Packet.tree (Option.some.inj found).symm
  · contradiction

private theorem parse_parts {n : Nat} {source suffix : Bits} {p : Packet n}
    (parsed : parse source = some (p,suffix)) :
    ∃ (level : Bits) (masks masses prices : Table) (afterPrices : Bits) (tree : Proof n),
      (ChargedSourceTables.tables source).1 = some ((level,[])::masks,masses,prices,afterPrices) ∧
      RefutationTreeWire.parse afterPrices = some (tree,suffix) ∧
      assemble (value level) masks masses prices tree = some p := by
  unfold parse parseRecorded at parsed
  obtain ⟨⟨headerAndMasks,masses,prices,afterPrices⟩,tables,rest⟩ := Option.bind_eq_some_iff.mp parsed
  cases headerAndMasks with
  | nil => simp at rest
  | cons header masks =>
    obtain ⟨level,padding⟩ := header
    cases padding with
    | cons b bs => simp at rest
    | nil =>
      dsimp only at rest
      obtain ⟨⟨tree,unread⟩,code,assembling⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨packet,stored,output⟩ := Option.bind_eq_some_iff.mp assembling
      change some (packet,unread) = some (p,suffix) at output
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj output)
      exact ⟨level,masks,masses,prices,afterPrices,tree,tables,code,stored⟩

theorem parse_tree_nodes {n : Nat} {source suffix : Bits} {p : Packet n}
    (parsed : parse source = some (p,suffix)) :
    MeasuredFactorRefutation.nodeCount p.tree + suffix.length ≤ source.length := by
  obtain ⟨_,_,_,_,_,_,tables,code,stored⟩ := parse_parts parsed
  rw [assemble_tree stored,ChargedSourceTables.tables_wire tables,List.length_append]
  exact (RefutationTreeWire.parse_nodes code).trans (Nat.le_add_left _ _)

theorem verify_paid {n : Nat} (A : Adjacency n) (w : Weights n) (p : Packet n) (B : Nat)
    (positive : 1 ≤ B) (factorFits : p.factor.bits.length ≤ B)
    (predecessorFits : (p.factor-1).bits.length ≤ B)
    (weightFits : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] B)
    (massFit : ∀ i : Fin p.upper.length, BinaryRational.StoredBounded (p.upper.get i).2 B)
    (priceFits : ∀ e : Edge n, BinaryRational.StoredBounded p.prices[(finProdFinEquiv e).val] B) :
    (verify A w p).2 ≤
      BinaryCertificateGuard.scalarBudget n p.upper.length B +
      MeasuredUpperCertificateGuard.structuralBudget n p.upper.length B +
      MeasuredFactorRefutation.budget n B (MeasuredFactorRefutation.nodeCount p.tree) + 4 :=
  MeasuredFactorRefutation.checkLeast_paid A w p.factor _ _ _ _ B positive factorFits predecessorFits
    weightFits massFit priceFits

private def maskOfCut {n : Nat} (cut : Finset (Edge n)) : Vector Bool (n*n) :=
  Vector.ofFn fun i => decide (finProdFinEquiv.symm i ∈ cut)

private theorem cutOfMask_ofCut {n : Nat} (cut : Finset (Edge n)) :
    cutOfMask (maskOfCut cut) = cut := by
  ext e
  simp only [cutOfMask,Finset.mem_filter,Finset.mem_univ,true_and,maskOfCut,Vector.getElem_ofFn,
    decide_eq_true_eq]
  change finProdFinEquiv.symm (finProdFinEquiv e) ∈ cut ↔ _
  rw [Equiv.symm_apply_apply]

private def stored (q : ℚ) : Fraction :=
  let r : ℚ≥0 := ⟨max q 0,le_max_right _ _⟩
  ⟨r.num.bits,r.den.bits,by simpa only [value_bits] using r.den_pos⟩

private theorem stored_value (q : ℚ) : BinaryCertificateGuard.massValue (stored q) = max q 0 := by
  let r : ℚ≥0 := ⟨max q 0,le_max_right _ _⟩
  have code : BinaryRational.decode (stored q) = RawNonnegativeRational.Code.ofNNRat r := by
    have fields {a b : RawNonnegativeRational.Code} (num : a.num = b.num) (den : a.den = b.den) : a = b := by
      cases a
      cases b
      simp_all
    apply fields
    · exact value_bits r.num
    · exact value_bits r.den
  change FractionalCoverRawCore.rational (BinaryRational.decode (stored q)) = _
  rw [code]
  change ((RawNonnegativeRational.Code.ofNNRat r).value : ℚ) = _
  rw [RawNonnegativeRational.Code.value_ofNNRat]
  rfl

private def ofParts {n s : Nat} (k : Nat) (cuts : Fin s → Finset (Edge n))
    (masses : Fin s → ℚ) (prices : Edge n → ℚ) (tree : Proof n) : Packet n :=
  ⟨k,List.ofFn (fun i => (maskOfCut (cuts i),stored (masses i))),
    Vector.ofFn (fun i => stored (prices (finProdFinEquiv.symm i))),tree⟩

private theorem verify_parts {n s : Nat} (A : Adjacency n) (w : Weights n) (k : Nat)
    (cuts : Fin s → Finset (Edge n)) (masses : Fin s → ℚ) (prices : Edge n → ℚ) (tree : Proof n) :
    (verify A w (ofParts k cuts masses prices tree)).1 =
      EdgeFactorRefutation.checkLeast A w k cuts (fun i => max (masses i) 0)
        (fun e => max (prices e) 0) tree := by
  have priceValue (e : Edge n) :
      BinaryCertificateGuard.massValue ((ofParts k cuts masses prices tree).prices[(finProdFinEquiv e).val]) =
        max (prices e) 0 := by
    simp only [ofParts,Vector.getElem_ofFn,stored_value]
    change max (prices (finProdFinEquiv.symm (finProdFinEquiv e))) 0 = _
    rw [Equiv.symm_apply_apply]
  have transport (z : Nat) (equal : z = s) :
      EdgeFactorRefutation.checkLeast A w k (fun i : Fin z => cuts (Fin.cast equal i))
        (fun i => max (masses (Fin.cast equal i)) 0) (fun e => max (prices e) 0) tree =
          EdgeFactorRefutation.checkLeast A w k cuts (fun i => max (masses i) 0)
            (fun e => max (prices e) 0) tree := by
    subst z
    rfl
  simp only [verify,MeasuredFactorRefutation.checkLeast_value,Function.comp_def,priceValue]
  simp only [ofParts,List.get_ofFn,cutOfMask_ofCut,stored_value]
  apply transport

def packetOf {n : Nat} (cert : RationalLeastFactorBuild.Certificate n) : Packet n :=
  match cert.lower with
  | none => ofParts cert.factor cert.upper.cut cert.upper.mass (fun _ => 0) .impossible
  | some (prices,proof) => ofParts cert.factor cert.upper.cut cert.upper.mass prices proof

theorem packetOf_verified {n : Nat} (A : Adjacency n) (w : Weights n)
    (cert : RationalLeastFactorBuild.Certificate n) (checked : cert.check A w = true) :
    (verify A w (packetOf cert)).1 = true := by
  unfold RationalLeastFactorBuild.Certificate.check at checked
  cases lower : cert.lower with
  | none =>
    rw [lower] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨upper,zero⟩ := checked
    have massValue : (fun i => max (cert.upper.mass i) 0) = cert.upper.mass :=
      funext fun i => max_eq_left ((of_decide_eq_true upper).2.2.1 i)
    change RationalUpperFactorCertificate.check A w cert.factor cert.upper.cut cert.upper.mass = true at upper
    rw [packetOf,lower,verify_parts,massValue,EdgeFactorRefutation.checkLeast,upper,of_decide_eq_true zero]
    rfl
  | some refutation =>
    obtain ⟨prices,proof⟩ := refutation
    rw [lower] at checked
    have original := checked
    simp only [EdgeFactorRefutation.checkLeast,Bool.and_eq_true] at checked
    obtain ⟨upper,below⟩ := checked
    have massValue : (fun i => max (cert.upper.mass i) 0) = cert.upper.mass :=
      funext fun i => max_eq_left ((of_decide_eq_true upper).2.2.1 i)
    by_cases zero : cert.factor = 0
    · rw [packetOf,lower,verify_parts,massValue,EdgeFactorRefutation.checkLeast,upper,zero]
      rfl
    · have predecessor : EdgeFactorRefutation.check A w (cert.factor-1) prices proof = true := by
        simpa [zero] using below
      simp only [EdgeFactorRefutation.check,Bool.and_eq_true] at predecessor
      have priceValue : (fun e => max (prices e) 0) = prices := funext fun e =>
        max_eq_left (of_decide_eq_true predecessor.1 e)
      simpa [packetOf,lower,verify_parts,massValue,priceValue] using original

def generate {n : Nat} (A : Adjacency n) (w : Weights n) : Option Bits :=
  (RationalLeastFactorBuild.build A w).map (fun cert => encode (packetOf cert))

theorem generate_complete {n : Nat} (A : Adjacency n) (w : Weights n) (suffix : Bits) :
    ∃ wire fee, generate A w = some wire ∧
      run (MeasuredRescaleWire.encode A w) (wire++suffix) =
        some (RationalInstanceEdgeFactor.least A w,(true,fee),suffix) := by
  obtain ⟨cert,found⟩ := RationalLeastFactorBuild.build_total A w
  have checked := (RationalLeastFactorBuild.build_spec A w found).1
  have factor : (packetOf cert).factor = RationalInstanceEdgeFactor.least A w := by
    unfold packetOf
    split <;> exact RationalLeastFactorBuild.check_sound A w cert checked
  refine ⟨encode (packetOf cert),(verify A w (packetOf cert)).2,?_,?_⟩
  · simp only [generate,found,Option.map_some]
  · rw [run_encode,factor]
    exact congrArg (fun pass => some (RationalInstanceEdgeFactor.least A w,
      (pass,(verify A w (packetOf cert)).2),suffix)) (packetOf_verified A w cert checked)

def generateSource (source : Bits) : Option Bits := do
  let ⟨_,A,w⟩ ← MeasuredRescaleWire.unpack source
  generate A w

theorem generateSource_complete {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (suffix : Bits) :
    ∃ wire fee, generateSource source = some wire ∧
      run source (wire++suffix) = some (RationalInstanceEdgeFactor.least A w,(true,fee),suffix) := by
  obtain ⟨wire,fee,generated,verified⟩ := generate_complete A w suffix
  refine ⟨wire,fee,?_,?_⟩
  · unfold generateSource
    rw [decoded]
    exact generated
  · rw [run_value,decoded]
    rw [run_value,MeasuredRescaleWire.unpack_encode] at verified
    exact verified

/-- Parse the certificate, recording both table framing and tree decoding work. -/
def parseTreeRecorded {n : Nat} (source : Bits) : Option (Packet n × Bits) × Nat :=
  let tables := ChargedSourceTables.tables source
  match tables.1 with
  | some ((level,[]) :: masks,masses,prices,afterPrices) =>
    let proof := RefutationTreeWire.parsePaid (n := n) afterPrices
    let packet := do
      let (tree,suffix) ← proof.1
      let p ← assemble (value level) masks masses prices tree
      pure (p,suffix)
    (packet,tables.2+proof.2)
  | _ => (none,tables.2)

theorem parseTreeRecorded_value {n : Nat} (source : Bits) :
    (parseTreeRecorded (n := n) source).1 = parse source := by
  cases found : (ChargedSourceTables.tables source).1 with
  | none => simp [parseTreeRecorded,parse,parseRecorded,found]
  | some data =>
    obtain ⟨first,masses,prices,afterPrices⟩ := data
    cases first with
    | nil => simp [parseTreeRecorded,parse,parseRecorded,found]
    | cons header masks =>
      obtain ⟨level,padding⟩ := header
      cases padding <;>
        simp [parseTreeRecorded,parse,parseRecorded,found,RefutationTreeWire.parsePaid_value]

theorem parseTreeRecorded_paid {n : Nat} (source : Bits) :
    (parseTreeRecorded (n := n) source).2 ≤
      35*source.length+34 + (RefutationTreeWire.parserRate n*source.length+2) := by
  have tablesPaid := ChargedSourceTables.tables_paid source
  cases found : (ChargedSourceTables.tables source).1 with
  | none =>
    simp only [parseTreeRecorded,found]
    exact tablesPaid.trans (Nat.le_add_right _ _)
  | some data =>
    obtain ⟨first,masses,prices,afterPrices⟩ := data
    cases first with
    | nil =>
      simp only [parseTreeRecorded,found]
      exact tablesPaid.trans (Nat.le_add_right _ _)
    | cons header masks =>
      obtain ⟨level,padding⟩ := header
      cases padding with
      | cons bit tail =>
        simp only [parseTreeRecorded,found]
        exact tablesPaid.trans (Nat.le_add_right _ _)
      | nil =>
        have rest : afterPrices.length ≤ source.length := by
          rw [ChargedSourceTables.tables_wire found,List.length_append]
          exact Nat.le_add_left _ _
        have tree := (RefutationTreeWire.parsePaid_budget (n := n) afterPrices).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ rest) _)
        simp only [parseTreeRecorded,found]
        exact Nat.add_le_add tablesPaid tree

/-- The outer fee covers graph decoding, certificate table framing and tree parsing.
The returned inner fee is the certificate checker charge. -/
def runTreeRecorded (graphSource certificateSource : Bits) : Option Outcome × Nat :=
  let graph := MeasuredRescaleWire.unpackPaid graphSource
  match graph.1 with
  | none => (none,graph.2)
  | some ⟨n,A,w⟩ =>
    let certificate := parseTreeRecorded (n := n) certificateSource
    (certificate.1.map fun (p,suffix) => (p.factor,verify A w p,suffix),graph.2+certificate.2)

theorem runTreeRecorded_value (graphSource certificateSource : Bits) :
    (runTreeRecorded graphSource certificateSource).1 = run graphSource certificateSource := by
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp [runTreeRecorded,run,runRecorded,found]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    simp only [runTreeRecorded,run,runRecorded,found,parseTreeRecorded_value,parse]

theorem runTreeRecorded_paid {graphSource certificateSource : Bits} {n : Nat}
    {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩) :
    (runTreeRecorded graphSource certificateSource).2 ≤ (MeasuredRescaleWire.unpackPaid graphSource).2 +
      (35*certificateSource.length+34 + (RefutationTreeWire.parserRate n*certificateSource.length+2)) := by
  have found := (MeasuredRescaleWire.unpackPaid_value graphSource).trans decoded
  simp only [runTreeRecorded,found]
  exact Nat.add_le_add_left (parseTreeRecorded_paid (n := n) certificateSource) _

private theorem mapM_fields {C R : Type} (decode : C → Option R) {xs : List C} {ys : List R}
    (parsed : xs.mapM decode = some ys) :
    ys.length = xs.length ∧ ∀ r ∈ ys, ∃ x ∈ xs, decode x = some r := by
  induction xs generalizing ys with
  | nil =>
    have none : ([] : List R) = ys := Option.some.inj parsed
    subst ys
    simp
  | cons x xs ih =>
    cases head : decode x with
    | none => simp [head] at parsed
    | some y =>
      cases tail : xs.mapM decode with
      | none => simp [head,tail] at parsed
      | some rest =>
        have eq : y::rest = ys := by simpa [List.mapM_cons,head,tail] using parsed
        obtain ⟨length,present⟩ := ih tail
        subst ys
        refine ⟨by simp [length],?_⟩
        intro r member
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨x,List.mem_cons_self,head⟩
        · obtain ⟨other,inTail,produced⟩ := present r later
          exact ⟨other,List.mem_cons_of_mem _ inTail,produced⟩

private theorem table_fields (rows : Table) :
    rows.length ≤ (SourceRowTableProgram.encode rows).length ∧
      ∀ row ∈ rows, row.1.length ≤ (SourceRowTableProgram.encode rows).length ∧
        row.2.length ≤ (SourceRowTableProgram.encode rows).length := by
  induction rows with
  | nil => simp [SourceRowTableProgram.encode]
  | cons row rows ih =>
    obtain ⟨a,b⟩ := row
    simp only [List.length_cons,SourceRowTableProgram.encode,List.length_append,SelfDelimitedWordProgram.encode_length]
    refine ⟨by omega,?_⟩
    intro row member
    rcases List.mem_cons.mp member with rfl | next
    · dsimp only
      omega
    · obtain ⟨left,right⟩ := ih.2 row next
      exact ⟨by omega,by omega⟩

private theorem fraction_fits {row : Bits × Bits} {q : Fraction} (parsed : readFraction row = some q)
    {cap : Nat} (numerator : row.1.length ≤ cap) (denominator : row.2.length ≤ cap) :
    BinaryRational.StoredBounded q cap := by
  obtain ⟨a,b⟩ := row
  by_cases zero : (BinaryArithmetic.isZero b).1 = true
  · simp [readFraction,BinaryRational.fromBits,zero] at parsed
  · unfold readFraction BinaryRational.fromBits at parsed
    dsimp only at parsed
    rw [dite_eq_right zero] at parsed
    have same := Option.some.inj parsed
    subst q
    exact ⟨numerator,denominator⟩

private structure TableFits (rows : Table) (cap : Nat) : Prop where
  count : rows.length ≤ cap
  field : ∀ row ∈ rows, row.1.length ≤ cap ∧ row.2.length ≤ cap

private theorem table_fits (rows : Table) {cap : Nat} (bound : (SourceRowTableProgram.encode rows).length ≤ cap) :
    TableFits rows cap :=
  ⟨(table_fields rows).1.trans bound,fun row present =>
    ⟨((table_fields rows).2 row present).1.trans bound,
      ((table_fields rows).2 row present).2.trans bound⟩⟩

private theorem tables_fits {source afterPrices : Bits} {headerAndMasks masses prices : Table}
    (found : (ChargedSourceTables.tables source).1 = some (headerAndMasks,masses,prices,afterPrices)) :
    TableFits headerAndMasks source.length ∧ TableFits masses source.length ∧ TableFits prices source.length := by
  have shape := congrArg List.length (ChargedSourceTables.tables_wire found)
  simp only [PackingSourceInput.encode,List.length_append] at shape
  exact ⟨table_fits _ (by omega),table_fits _ (by omega),table_fits _ (by omega)⟩

private theorem assemble_bounds {n factor cap : Nat} {masks masses prices : Table}
    {tree : Proof n} {p : Packet n} (read : assemble factor masks masses prices tree = some p)
    (massFits : TableFits masses cap) (priceFits : TableFits prices cap) :
    p.factor = factor ∧ p.upper.length ≤ cap ∧
      (∀ i : Fin p.upper.length, BinaryRational.StoredBounded (p.upper.get i).2 cap) ∧
      ∀ e : Edge n, BinaryRational.StoredBounded p.prices[(finProdFinEquiv e).val] cap := by
  unfold assemble at read
  obtain ⟨cuts,_,readMass⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨weights,massesParsed,readPrice⟩ := Option.bind_eq_some_iff.mp readMass
  obtain ⟨stored,pricesParsed,matchResult⟩ := Option.bind_eq_some_iff.mp readPrice
  split at matchResult
  · rename_i sizes
    have same := Option.some.inj matchResult
    subst p
    obtain ⟨len,members⟩ := mapM_fields readFraction massesParsed
    have massesFit (q : Fraction) (member : q ∈ weights) : BinaryRational.StoredBounded q cap := by
      obtain ⟨raw,present,decoded⟩ := members q member
      obtain ⟨num,den⟩ := massFits.field raw present
      exact fraction_fits decoded num den
    have pricesFit (q : Fraction) (member : q ∈ stored) : BinaryRational.StoredBounded q cap := by
      obtain ⟨raw,present,decoded⟩ := (mapM_fields readFraction pricesParsed).2 q member
      obtain ⟨num,den⟩ := priceFits.field raw present
      exact fraction_fits decoded num den
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [List.length_zip,len]
      exact (min_le_right _ _).trans massFits.count
    · intro i
      exact massesFit _ (List.of_mem_zip (List.get_mem _ _)).2
    · intro e
      apply pricesFit
      have index : (finProdFinEquiv e).val < stored.length :=
        sizes.1.symm ▸ (finProdFinEquiv e).isLt
      simpa only [Vector.getElem_mk,List.getElem_toArray] using
        List.getElem_mem (l := stored) index
  · contradiction

theorem parsed_fields {n : Nat} {source suffix : Bits} {p : Packet n}
    (parsed : parse source = some (p,suffix)) :
    p.factor.bits.length ≤ source.length ∧ p.upper.length ≤ source.length ∧
      (∀ i : Fin p.upper.length, BinaryRational.StoredBounded (p.upper.get i).2 source.length) ∧
      ∀ e : Edge n, BinaryRational.StoredBounded p.prices[(finProdFinEquiv e).val] source.length := by
  obtain ⟨level,_,_,_,_,_,tables,_,stored⟩ := parse_parts parsed
  obtain ⟨headerFits,massFits,priceFits⟩ := tables_fits tables
  obtain ⟨factor,count,masses,prices⟩ := assemble_bounds stored massFits priceFits
  have rawWidth := (headerFits.field _ List.mem_cons_self).1
  have canonicalWidth : (value level).bits.length ≤ level.length :=
    ((Nat.size_eq_bits_len (value level)).trans (BinaryArithmetic.trim_length level).symm).le.trans
      (BinaryArithmetic.trim_spec level).2.2.1
  exact ⟨factor.symm ▸ canonicalWidth.trans rawWidth,count,masses,prices⟩

def checkSourceBudget (n rows width certificateLength : Nat) : Nat :=
  BinaryCertificateGuard.scalarBudget n rows width +
    MeasuredUpperCertificateGuard.structuralBudget n rows width +
    MeasuredFactorRefutation.budget n width certificateLength + 4

private theorem fits_mono {r : Fraction} {small large : Nat}
    (fit : BinaryRational.StoredBounded r small) (le : small ≤ large) :
    BinaryRational.StoredBounded r large := ⟨fit.1.trans le,fit.2.trans le⟩

theorem verify_source_paid {n : Nat} {A : Adjacency n} {w : Weights n}
    {graphSource certificateSource suffix : Bits} {p : Packet n}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩)
    (parsed : parse certificateSource = some (p,suffix)) :
    (verify A w p).2 ≤ checkSourceBudget n p.upper.length
      (graphSource.length+certificateSource.length+1) certificateSource.length := by
  let width := graphSource.length+certificateSource.length+1
  have graphFits := (MeasuredRescaleWire.unpack_fields decoded).2
  obtain ⟨factor,_,masses,prices⟩ := parsed_fields parsed
  have pred : (p.factor-1).bits.length ≤ p.factor.bits.length := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le p.factor 1)
  have nodes := (Nat.le_add_right (MeasuredFactorRefutation.nodeCount p.tree) suffix.length).trans
    (parse_tree_nodes parsed)
  have checked := verify_paid A w p width (by dsimp [width]; omega)
    (factor.trans (by dsimp [width]; omega)) (pred.trans (factor.trans (by dsimp [width]; omega)))
    (fun e => fits_mono (graphFits e.1 e.2) (by dsimp [width]; omega))
    (fun i => fits_mono (masses i) (by dsimp [width]; omega))
    (fun e => fits_mono (prices e) (by dsimp [width]; omega))
  have lowerMonotone :
      MeasuredFactorRefutation.budget n width (MeasuredFactorRefutation.nodeCount p.tree) ≤
        MeasuredFactorRefutation.budget n width certificateSource.length := by
    unfold MeasuredFactorRefutation.budget
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ nodes) _) _
  unfold checkSourceBudget
  exact checked.trans (Nat.add_le_add_right (Nat.add_le_add_left lowerMonotone _) _)

def framingSourceBudget (n graphLength certificateLength : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n graphLength +
    (35*certificateLength+34 + (RefutationTreeWire.parserRate n*certificateLength+2))

/-- Bound the two recorded fees using decoded dimension and actual input lengths,
even if the well-framed supplied certificate fails verification. -/
theorem runTreeRecorded_source_paid {n : Nat} {A : Adjacency n} {w : Weights n}
    {graphSource certificateSource suffix : Bits} {level fee frameFee : Nat} {accepted : Bool}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩)
    (outcome : runTreeRecorded graphSource certificateSource = (some (level,(accepted,fee),suffix),frameFee)) :
    ∃ p : Packet n, parse certificateSource = some (p,suffix) ∧ p.factor = level ∧
      n ≤ graphSource.length ∧ p.upper.length ≤ certificateSource.length ∧
      frameFee + fee ≤ framingSourceBudget n graphSource.length certificateSource.length +
        checkSourceBudget n p.upper.length (graphSource.length+certificateSource.length+1) certificateSource.length := by
  have recorded := runTreeRecorded_paid (certificateSource := certificateSource) decoded
  rw [outcome] at recorded
  have graphFee := MeasuredRescaleWire.unpackPaid_paid graphSource
  rw [MeasuredRescaleWire.unpackPaid_value,decoded] at graphFee
  have frameBound : frameFee ≤ framingSourceBudget n graphSource.length certificateSource.length :=
    recorded.trans (Nat.add_le_add_right graphFee _)
  have result : run graphSource certificateSource = some (level,(accepted,fee),suffix) :=
    (runTreeRecorded_value _ _).symm.trans (congrArg Prod.fst outcome)
  rw [run_value,decoded] at result
  change (parse (n := n) certificateSource).bind _ = _ at result
  obtain ⟨⟨p,rest⟩,parsed,body⟩ := Option.bind_eq_some_iff.mp result
  change some (p.factor,verify A w p,rest) = some (level,(accepted,fee),suffix) at body
  obtain ⟨sameLevel,tail⟩ := Prod.mk.inj (Option.some.inj body)
  obtain ⟨equal,rfl⟩ := Prod.mk.inj tail
  refine ⟨p,parsed,sameLevel,(MeasuredRescaleWire.unpack_fields decoded).1,(parsed_fields parsed).2.1,?_⟩
  have feeEq : (verify A w p).2 = fee := congrArg Prod.snd equal
  have checkBound := verify_source_paid decoded parsed
  rw [feeEq] at checkBound
  exact Nat.add_le_add frameBound checkBound

open PhysicalCoverAccess (Read)

private theorem readBind_value {C R : Type} (first : Read C) (later : C → Read R) :
    (Read.bind first later).1 = first.1.bind (fun c => (later c).1) :=
  Read.bind_value first later

private def scanRows {C R : Type} (decode : C → Read R) : List C → Read (List R)
  | [] => (some [],1)
  | row::rows =>
    let reached := Read.bind (decode row) fun one =>
      Read.bind (scanRows decode rows) fun rest =>
        (pure (one::rest) : Read (List R))
    (reached.1,reached.2+5)

private theorem scanRows_value {C R : Type} (decode : C → Read R) (xs : List C) :
    (scanRows decode xs).1 = xs.mapM (fun r => (decode r).1) := by
  induction xs with
  | nil => rfl
  | cons row rows ih =>
    simp only [scanRows,readBind_value,Read.pure_value,ih,List.mapM_cons]
    rfl

private theorem scanRows_paid {C R : Type} (decode : C → Read R) (xs : List C) (cap : Nat)
    (paid : ∀ row ∈ xs, (decode row).2 ≤ cap) :
    (scanRows decode xs).2 ≤ xs.length*(cap+5)+1 := by
  induction xs with
  | nil => simp [scanRows]
  | cons row rows ih =>
    have head := paid row List.mem_cons_self
    have tail := ih (fun r h => paid r (List.mem_cons_of_mem _ h))
    let next (r : R) : Read (List R) := Read.bind (scanRows decode rows) fun rest => pure (r::rest)
    have total := Read.bind_bound head (k := next)
      (fun _ _ => Read.bind_bound tail (later := 0) (fun _ _ => Nat.le_refl 0))
    change (Read.bind (decode row) next).2 ≤ cap+(rows.length*(cap+5)+1+0) at total
    change (Read.bind (decode row) next).2+5 ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def paidFraction (row : Bits × Bits) : Read Fraction :=
  BinaryRational.fromBits row.1 row.2

private def paidMask (n : Nat) (row : Bits × Bits) : Read (Vector Bool n) :=
  (readMatrixRow n row,12*(row.1.length+row.2.length+1)+n+6)

private def assemblePaid {n : Nat} (factor : Bits) (masks masses prices : Table) (tree : Proof n) :
    Read (Packet n) :=
  let level := DirectNaturalView.decode factor
  let decoded := Read.bind (scanRows (paidMask (n*n)) masks) fun cuts =>
    Read.bind (scanRows paidFraction masses) fun weights =>
      Read.bind (scanRows paidFraction prices) fun stored =>
        if fits : stored.length = n*n ∧ cuts.length = weights.length then
          (some ⟨level.1,cuts.zip weights,⟨stored.toArray,by simpa using fits.1⟩,tree⟩,0)
        else (none,0)
  (decoded.1,level.2+decoded.2+16*(masks.length+masses.length+prices.length+1))

private theorem assemblePaid_value {n : Nat} (factor : Bits) (masks masses prices : Table) (tree : Proof n) :
    (assemblePaid factor masks masses prices tree).1 = assemble (value factor) masks masses prices tree := by
  simp only [assemblePaid,readBind_value,scanRows_value,paidMask,paidFraction,
    DirectNaturalView.decode_eq,BinaryNaturalView.decode_value]
  unfold assemble readFraction
  cases cm : masks.mapM (readMatrixRow (n*n)) with
  | none => simp
  | some cuts =>
    cases mm : masses.mapM (fun row => (BinaryRational.fromBits row.1 row.2).1) with
    | none => simp
    | some weights =>
      cases pp : prices.mapM (fun row => (BinaryRational.fromBits row.1 row.2).1) with
      | none => simp
      | some stored =>
        by_cases fits : stored.length = n*n ∧ cuts.length = weights.length <;>
          simp [fits]

def assemblySourceBudget (n span : Nat) : Nat :=
  16*(span+1)^2 +
    (span*(12*(2*span+1)+n*n+11)+1) +
    2*(span*(32*(span+1)^2+5)+1) + 16*(3*span+1)

private theorem assemblePaid_paid {n : Nat} (factor : Bits) (masks masses prices : Table) (tree : Proof n)
    {span : Nat} (levelFits : factor.length ≤ span)
    (maskFits : TableFits masks span) (massFits : TableFits masses span) (priceFits : TableFits prices span) :
    (assemblePaid factor masks masses prices tree).2 ≤ assemblySourceBudget n span := by
  let maskCap := 12*(2*span+1)+n*n+6
  let fracCap := 32*(span+1)^2
  have maskEach (row : Bits × Bits) (mem : row ∈ masks) : (paidMask (n*n) row).2 ≤ maskCap := by
    obtain ⟨first,second⟩ := maskFits.field row mem
    unfold paidMask maskCap
    dsimp only
    omega
  have fracEach (row : Bits × Bits) (bound : row.2.length ≤ span) : (paidFraction row).2 ≤ fracCap := by
    have h := BinaryRational.fromBits_charge row.1 row.2
    unfold paidFraction fracCap
    exact h.trans (by nlinarith)
  have maskPaid := scanRows_paid (paidMask (n*n)) masks maskCap maskEach
  have massPaid := scanRows_paid paidFraction masses fracCap (fun r h => fracEach r (massFits.field r h).2)
  have pricePaid := scanRows_paid paidFraction prices fracCap (fun r h => fracEach r (priceFits.field r h).2)
  have maskBound := maskPaid.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ maskFits.count) 1)
  have massBound := massPaid.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ massFits.count) 1)
  have priceBound := pricePaid.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ priceFits.count) 1)
  have factorBound : (DirectNaturalView.decode factor).2 ≤ 16*(span+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid factor).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right levelFits 1) _))
  let decoded := Read.bind (scanRows (paidMask (n*n)) masks) fun cuts =>
    Read.bind (scanRows paidFraction masses) fun weights =>
      Read.bind (scanRows paidFraction prices) fun stored =>
        if fits : stored.length = n*n ∧ cuts.length = weights.length then
          (some (⟨(DirectNaturalView.decode factor).1,cuts.zip weights,⟨stored.toArray,by simpa using fits.1⟩,tree⟩ :
            Packet n),0)
        else (none,0)
  have fields : decoded.2 ≤ (span*(maskCap+5)+1)+(span*(fracCap+5)+1)+(span*(fracCap+5)+1) := by
    unfold decoded
    calc
      _ ≤ (span*(maskCap+5)+1)+((span*(fracCap+5)+1)+((span*(fracCap+5)+1)+0)) := by
        apply Read.bind_bound maskBound
        intro _ _
        apply Read.bind_bound massBound
        intro _ _
        apply Read.bind_bound priceBound
        intro _ _
        split <;> rfl
      _ = _ := by omega
  have fee := Nat.add_le_add
    (Nat.add_le_add factorBound fields)
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add maskFits.count massFits.count) priceFits.count) 1))
  change (DirectNaturalView.decode factor).2+decoded.2+16*(masks.length+masses.length+prices.length+1) ≤ _
  exact fee.trans_eq (by unfold assemblySourceBudget maskCap fracCap; ring)

/-- Include construction of typed certificate records in the reported parsing fee. -/
def parseAssemblyRecorded {n : Nat} (source : Bits) : Read (Packet n × Bits) :=
  let tables := ChargedSourceTables.tables source
  match tables.1 with
  | some ((level,[]) :: masks,masses,prices,afterPrices) =>
    let proof := RefutationTreeWire.parsePaid (n := n) afterPrices
    let decoded := Read.bind proof fun (tree,suffix) =>
      Read.bind (assemblePaid level masks masses prices tree) fun p =>
        (pure (p,suffix) : Read (Packet n × Bits))
    (decoded.1,tables.2+decoded.2)
  | _ => (none,tables.2)

theorem parseAssemblyRecorded_value {n : Nat} (source : Bits) :
    (parseAssemblyRecorded (n := n) source).1 = (parseTreeRecorded (n := n) source).1 := by
  cases found : (ChargedSourceTables.tables source).1 with
  | none => simp [parseAssemblyRecorded,parseTreeRecorded,found]
  | some data =>
    obtain ⟨first,masses,prices,afterPrices⟩ := data
    cases first with
    | nil => simp [parseAssemblyRecorded,parseTreeRecorded,found]
    | cons header masks =>
      obtain ⟨level,padding⟩ := header
      cases padding with
      | cons bit bits => simp [parseAssemblyRecorded,parseTreeRecorded,found]
      | nil =>
        simp only [parseAssemblyRecorded,parseTreeRecorded,found,readBind_value,assemblePaid_value,Read.pure_value]
        rfl

theorem parseAssemblyRecorded_paid {n : Nat} (source : Bits) :
    (parseAssemblyRecorded (n := n) source).2 ≤
      (parseTreeRecorded (n := n) source).2 + assemblySourceBudget n source.length := by
  cases found : (ChargedSourceTables.tables source).1 with
  | none => simp [parseAssemblyRecorded,parseTreeRecorded,found]
  | some data =>
    obtain ⟨first,masses,prices,afterPrices⟩ := data
    cases first with
    | nil => simp [parseAssemblyRecorded,parseTreeRecorded,found]
    | cons header masks =>
      obtain ⟨level,padding⟩ := header
      cases padding with
      | cons bit bits => simp [parseAssemblyRecorded,parseTreeRecorded,found]
      | nil =>
        obtain ⟨headerFits,massFits,priceFits⟩ := tables_fits found
        have levelFits := (headerFits.field _ List.mem_cons_self).1
        have maskFits : TableFits masks source.length :=
          ⟨(Nat.le_succ _).trans headerFits.count,fun r h =>
            headerFits.field r (List.mem_cons_of_mem _ h)⟩
        let proof := RefutationTreeWire.parsePaid (n := n) afterPrices
        let next : Proof n × Bits → Read (Packet n × Bits) := fun (tree,suffix) =>
          Read.bind (assemblePaid level masks masses prices tree) fun p =>
            (pure (p,suffix) : Read (Packet n × Bits))
        have bound : (Read.bind proof next).2 ≤ proof.2+assemblySourceBudget n source.length := by
          apply Read.bind_bound (le_rfl : proof.2 ≤ proof.2)
          rintro ⟨tree,suffix⟩ _
          have budget := assemblePaid_paid level masks masses prices tree levelFits maskFits massFits priceFits
          exact (Read.bind_bound budget (later := 0) (fun _ _ => Nat.le_refl 0)).trans_eq (Nat.add_zero _)
        simp only [parseAssemblyRecorded,parseTreeRecorded,found]
        simpa only [proof,next,Nat.add_assoc] using Nat.add_le_add_left bound (ChargedSourceTables.tables source).2

/-- Decode graph, table framing, predecessor tree, and packet fields, recording those stage fees. -/
def runAssemblyRecorded (graphSource certificateSource : Bits) : Option Outcome × Nat :=
  let graph := MeasuredRescaleWire.unpackPaid graphSource
  match graph.1 with
  | none => (none,graph.2)
  | some ⟨n,A,w⟩ =>
    let certificate := parseAssemblyRecorded (n := n) certificateSource
    (certificate.1.map fun (p,suffix) => (p.factor,verify A w p,suffix),graph.2+certificate.2)

theorem runAssemblyRecorded_value (graphSource certificateSource : Bits) :
    (runAssemblyRecorded graphSource certificateSource).1 = (runTreeRecorded graphSource certificateSource).1 := by
  cases found : (MeasuredRescaleWire.unpackPaid graphSource).1 with
  | none => simp only [runAssemblyRecorded,runTreeRecorded,found]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    simp only [runAssemblyRecorded,runTreeRecorded,found,parseAssemblyRecorded_value]

private theorem runAssemblyRecorded_outer_paid {n : Nat} {A : Adjacency n} {w : Weights n}
    {graphSource certificateSource : Bits}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩) :
    (runAssemblyRecorded graphSource certificateSource).2 ≤ (runTreeRecorded graphSource certificateSource).2 +
      assemblySourceBudget n certificateSource.length := by
  have found := (MeasuredRescaleWire.unpackPaid_value graphSource).trans decoded
  simp only [runAssemblyRecorded,runTreeRecorded,found,Nat.add_assoc]
  exact Nat.add_le_add_left (parseAssemblyRecorded_paid (n := n) certificateSource) _

theorem runAssemblyRecorded_source_paid {n : Nat} {A : Adjacency n} {w : Weights n}
    {graphSource certificateSource suffix : Bits} {level fee frameFee : Nat} {accepted : Bool}
    (decoded : MeasuredRescaleWire.unpack graphSource = some ⟨n,A,w⟩)
    (outcome : runAssemblyRecorded graphSource certificateSource = (some (level,(accepted,fee),suffix),frameFee)) :
    ∃ p : Packet n, parse certificateSource = some (p,suffix) ∧ p.factor = level ∧
      n ≤ graphSource.length ∧ p.upper.length ≤ certificateSource.length ∧
      frameFee+fee ≤ framingSourceBudget n graphSource.length certificateSource.length +
        assemblySourceBudget n certificateSource.length +
        checkSourceBudget n p.upper.length (graphSource.length+certificateSource.length+1)
          certificateSource.length := by
  have outer := runAssemblyRecorded_outer_paid (certificateSource := certificateSource) decoded
  rw [outcome] at outer
  have same := (runAssemblyRecorded_value graphSource certificateSource).symm.trans (congrArg Prod.fst outcome)
  have original : runTreeRecorded graphSource certificateSource =
      (some (level,(accepted,fee),suffix),(runTreeRecorded graphSource certificateSource).2) :=
    Prod.ext same rfl
  obtain ⟨p,parsed,levelEq,graphBound,rowsBound,paid⟩ := runTreeRecorded_source_paid decoded original
  exact ⟨p,parsed,levelEq,graphBound,rowsBound,by omega⟩

end DirectedFlowCutGap.LeastFactorCertificateWire
