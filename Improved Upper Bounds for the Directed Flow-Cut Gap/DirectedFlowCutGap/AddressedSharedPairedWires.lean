import DirectedFlowCutGap.AddressedPairedVertex
import DirectedFlowCutGap.AddressedPairedEdge

/-! Reuse the canonical fractional plan across both rounding modes. The
optional results remain those of the proved paired fair-tape entries. -/
namespace DirectedFlowCutGap.AddressedSharedPairedWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedClosedChainRounding (run)
open AddressedCompactFramedWires (vertexEntry edgeEntry vertexEntry_value edgeEntry_value)
open AddressedFractionalEntry (VertexData EdgeData vertexSpec edgeSpec)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open MeasuredPairedCutSearch (addWork run_addWork run_refines unpack_map)

private theorem assembled {A B : Type} (entry : Read A) (finish : A → Read B)
    (data : A) (found : entry.1=some data) :
    entry >>= finish = ((finish data).1,entry.2+(finish data).2) := by
  change Read.bind entry finish= _
  unfold Read.bind
  rw [found]

private def vertexMode {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (data : VertexData n) (tape : Bits) :
    Read (EncodedVertexSolver.Output n × Bits) :=
  let out := AddressedPlanAmplification.vertexWithRounding run κ mode data.1 data.2 tape
  (out.1.map PhysicalAmplifiedVertexSolver.Result.observe,out.2)

private theorem vertexMode_eq {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (data : VertexData n)
    (source tape : Bits) (found : (vertexEntry source).1=some ⟨n,data⟩) :
    AddressedPairedVertex.one n κ mode source tape =
      ((vertexMode κ mode data tape).1,(vertexEntry source).2+(vertexMode κ mode data tape).2+4) := by
  have wire : AddressedClosedChainWires.vertex κ mode source tape =
      ((vertexMode κ mode data tape).1.map (fun x => (⟨n,x⟩ : VertexOutput)),
        (vertexEntry source).2+(vertexMode κ mode data tape).2) := by
    unfold AddressedClosedChainWires.vertex AddressedCompactFramedWires.vertexUsing AddressedPackedVertexWire.vertexUsing
    rw [assembled _ _ _ found]
    simp only [vertexMode,Option.map_map,Function.comp_def]
    rfl
  simp only [AddressedPairedVertex.one,wire,unpack_map]

private def vertexOn {n : ℕ} (κ : ℕ) (data : VertexData n) (tape : Bits) : Read (EncodedVertexSolver.Output n × Bits) :=
  MeasuredPairedCutSearch.run (BinaryCutPriceSelection.cutScore data.1.costs)
    (vertexMode κ .mass data) (vertexMode κ .size data) tape

private def pack {A : ℕ → Type} (n : ℕ) (out : Read (A n × Bits)) : Read (Σ m, A m × Bits) :=
  (out.1.map (fun x => ⟨n,x⟩),out.2+6)

def vertexUsing (entry : Bits → Read (Σ n, VertexData n)) (κ : ℕ) (source tape : Bits) :
    Read VertexOutput :=
  entry source >>= fun ⟨n,data⟩ => pack n (vertexOn κ data tape)

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  vertexUsing vertexEntry κ source tape

private theorem bind_replace {A B : Type} (old next : Read A) (finish : A → Read B)
    (same : next.1=old.1) :
    (Read.bind next finish).1=(Read.bind old finish).1 ∧
      (Read.bind next finish).2+old.2=(Read.bind old finish).2+next.2 := by
  unfold Read.bind
  rw [same]
  cases old.1 <;> simp [Nat.add_comm,Nat.add_left_comm]

theorem vertexUsing_replace (entry : Bits → Read (Σ n, VertexData n)) (κ : ℕ) (source tape : Bits)
    (same : (entry source).1=(vertexEntry source).1) :
    (vertexUsing entry κ source tape).1=(vertex κ source tape).1 ∧
      (vertexUsing entry κ source tape).2+(vertexEntry source).2=(vertex κ source tape).2+(entry source).2 :=
  bind_replace _ _ _ same

private theorem vertexOn_refines {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n)
    (data : VertexData n) (source tape : Bits) (same : data.1=D)
    (found : (vertexEntry source).1=some ⟨n,data⟩) :
    (vertexOn κ data tape).1=(AddressedPairedVertex.runOn κ D source tape).1 ∧
      (vertexEntry source).2+(vertexOn κ data tape).2≤(AddressedPairedVertex.runOn κ D source tape).2 := by
  let entry := (vertexEntry source).2
  let score := BinaryCutPriceSelection.cutScore D.costs
  have mass (bits : Bits) : (addWork entry (vertexMode κ .mass data) bits).1=
      (AddressedPairedVertex.one n κ .mass source bits).1 ∧
      (addWork entry (vertexMode κ .mass data) bits).2≤(AddressedPairedVertex.one n κ .mass source bits).2 := by
    rw [vertexMode_eq κ .mass data source bits found]
    exact ⟨rfl,Nat.le_add_right _ 4⟩
  have size (bits : Bits) : (vertexMode κ .size data bits).1=(AddressedPairedVertex.one n κ .size source bits).1 ∧
      (vertexMode κ .size data bits).2≤(AddressedPairedVertex.one n κ .size source bits).2 := by
    rw [vertexMode_eq κ .size data source bits found]
    exact ⟨rfl,(Nat.le_add_left _ _).trans (Nat.le_add_right _ 4)⟩
  have result := run_refines score _ _ _ _ mass size tape
  rw [run_addWork] at result
  simpa only [addWork,score,entry,vertexOn,AddressedPairedVertex.runOn,same] using result

set_option maxHeartbeats 750000 in
theorem vertex_refines (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedPairedVertex.run κ source tape).1 ∧
      (vertex κ source tape).2≤(AddressedPairedVertex.run κ source tape).2 := by
  have entry := vertexEntry_value source
  have validation := AddressedCompactSourceInput.vertex_value source
  cases parsed : EncodedVertexInput.parse source with
  | none =>
    rw [parsed,Option.map_none] at entry
    rw [parsed] at validation
    have charge : (vertexEntry source).2=(AddressedCompactSourceInput.vertex source).2 := by
      unfold vertexEntry AddressedFractionalEntry.vertexWithReader
      change (Read.bind (AddressedCompactSourceInput.vertex source) _).2=_
      unfold Read.bind
      rw [validation]
    unfold vertex vertexUsing AddressedPairedVertex.run
    change (Read.bind (vertexEntry source) _).1=(Read.bind (AddressedCompactSourceInput.vertex source) _).1 ∧
      (Read.bind (vertexEntry source) _).2≤(Read.bind (AddressedCompactSourceInput.vertex source) _).2
    simp only [Read.bind,entry,validation,charge,le_refl,and_self]
  | some parsedInput =>
    obtain ⟨n,D⟩ := parsedInput
    rw [parsed,Option.map_some] at entry
    rw [parsed] at validation
    let data := (vertexSpec ⟨n,D⟩).2
    have found : (vertexEntry source).1=some ⟨n,data⟩ := entry
    have result := vertexOn_refines κ D data source tape rfl found
    unfold vertex vertexUsing AddressedPairedVertex.run
    rw [assembled _ _ _ found,assembled _ _ _ validation]
    simp only [pack]
    refine ⟨congrArg (Option.map _) result.1,?_⟩
    omega

private def edgeMode {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (data : EdgeData n) (tape : Bits) :
    Read (EncodedEdgeSolver.Output n × Bits) :=
  let out := AddressedEdgeAmplification.edgeWithRounding run κ data.1 mode data.2.1 data.2.2 tape
  (out.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe,out.2)

private theorem edgeMode_eq {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (data : EdgeData n)
    (source tape : Bits) (found : (edgeEntry source).1=some ⟨n,data⟩) :
    AddressedPairedEdge.one n κ mode source tape =
      ((edgeMode κ mode data tape).1,(edgeEntry source).2+(edgeMode κ mode data tape).2+4) := by
  have wire : AddressedClosedChainWires.edge κ mode source tape =
      ((edgeMode κ mode data tape).1.map (fun x => (⟨n,x⟩ : EdgeOutput)),
        (edgeEntry source).2+(edgeMode κ mode data tape).2) := by
    unfold AddressedClosedChainWires.edge AddressedCompactFramedWires.edgeUsing AddressedPackedEdgeWire.edgeUsing
    rw [assembled _ _ _ found]
    simp only [edgeMode,Option.map_map,Function.comp_def]
    rfl
  simp only [AddressedPairedEdge.one,wire,unpack_map]

private def edgeOn {n : ℕ} (κ : ℕ) (data : EdgeData n) (tape : Bits) : Read (EncodedEdgeSolver.Output n × Bits) :=
  MeasuredPairedCutSearch.run (PhysicalPairedEdge.score data.2.1.costs)
    (edgeMode κ .mass data) (edgeMode κ .size data) tape

def edgeUsing (entry : Bits → Read (Σ n, EdgeData n)) (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  entry source >>= fun ⟨n,data⟩ => pack n (edgeOn κ data tape)

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  edgeUsing edgeEntry κ source tape

theorem edgeUsing_replace (entry : Bits → Read (Σ n, EdgeData n)) (κ : ℕ) (source tape : Bits)
    (same : (entry source).1=(edgeEntry source).1) :
    (edgeUsing entry κ source tape).1=(edge κ source tape).1 ∧
      (edgeUsing entry κ source tape).2+(edgeEntry source).2=(edge κ source tape).2+(entry source).2 :=
  bind_replace _ _ _ same

private theorem edgeOn_refines {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (data : EdgeData n) (source tape : Bits)
    (same : data.2.1=(PhysicalAmplifiedBinaryEdge.lineWithCost (PhysicalBinaryEdgeWire.decodeWithCost D).1).1)
    (found : (edgeEntry source).1=some ⟨n,data⟩) :
    (edgeOn κ data tape).1=(AddressedPairedEdge.runOn κ D source tape).1 ∧
      (edgeEntry source).2+(edgeOn κ data tape).2≤(AddressedPairedEdge.runOn κ D source tape).2 := by
  let entry := (edgeEntry source).2
  let score := PhysicalPairedEdge.score data.2.1.costs
  have mass (bits : Bits) : (addWork entry (edgeMode κ .mass data) bits).1=
      (AddressedPairedEdge.one n κ .mass source bits).1 ∧
      (addWork entry (edgeMode κ .mass data) bits).2≤(AddressedPairedEdge.one n κ .mass source bits).2 := by
    rw [edgeMode_eq κ .mass data source bits found]
    exact ⟨rfl,Nat.le_add_right _ 4⟩
  have size (bits : Bits) : (edgeMode κ .size data bits).1=(AddressedPairedEdge.one n κ .size source bits).1 ∧
      (edgeMode κ .size data bits).2≤(AddressedPairedEdge.one n κ .size source bits).2 := by
    rw [edgeMode_eq κ .size data source bits found]
    exact ⟨rfl,(Nat.le_add_left _ _).trans (Nat.le_add_right _ 4)⟩
  have result := run_refines score _ _ _ _ mass size tape
  rw [run_addWork] at result
  unfold AddressedPairedEdge.runOn
  dsimp only
  rw [← same]
  change (edgeOn κ data tape).1=_ ∧ entry+(edgeOn κ data tape).2≤_
  exact ⟨result.1,result.2.trans (Nat.le_add_left _ _)⟩

set_option maxHeartbeats 900000 in
theorem edge_refines (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedPairedEdge.run κ source tape).1 ∧
      (edge κ source tape).2≤(AddressedPairedEdge.run κ source tape).2 := by
  have entry := edgeEntry_value source
  have validation := AddressedCompactSourceInput.edge_value source
  cases parsed : EncodedEdgeInput.parse source with
  | none =>
    rw [parsed,Option.map_none] at entry
    rw [parsed] at validation
    have charge : (edgeEntry source).2=(AddressedCompactSourceInput.edge source).2 := by
      unfold edgeEntry AddressedFractionalEntry.edgeWithReader
      change (Read.bind (AddressedCompactSourceInput.edge source) _).2=_
      unfold Read.bind
      rw [validation]
    unfold edge edgeUsing AddressedPairedEdge.run
    change (Read.bind (edgeEntry source) _).1=(Read.bind (AddressedCompactSourceInput.edge source) _).1 ∧
      (Read.bind (edgeEntry source) _).2≤(Read.bind (AddressedCompactSourceInput.edge source) _).2
    simp only [Read.bind,entry,validation,charge,le_refl,and_self]
  | some parsedInput =>
    obtain ⟨n,D⟩ := parsedInput
    rw [parsed,Option.map_some] at entry
    rw [parsed] at validation
    let data := (edgeSpec ⟨n,D⟩).2
    have found : (edgeEntry source).1=some ⟨n,data⟩ := entry
    have line : data.2.1=(PhysicalAmplifiedBinaryEdge.lineWithCost (PhysicalBinaryEdgeWire.decodeWithCost D).1).1 := by
      simp only [data,edgeSpec,PhysicalBinaryEdgeWire.decode_value,PhysicalAmplifiedBinaryEdge.line_value]
    have result := edgeOn_refines κ D data source tape line found
    unfold edge edgeUsing AddressedPairedEdge.run
    rw [assembled _ _ _ found,assembled _ _ _ validation]
    simp only [pack]
    refine ⟨congrArg (Option.map _) result.1,?_⟩
    omega

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2≤p.eval (source.length+κ) := by
  obtain ⟨p,prior⟩ := AddressedPairedVertex.work_polynomial
  exact ⟨p,fun κ source tape => (vertex_refines κ source tape).2.trans (prior κ source tape)⟩

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2≤p.eval (source.length+κ) := by
  obtain ⟨p,prior⟩ := AddressedPairedEdge.work_polynomial
  exact ⟨p,fun κ source tape => (edge_refines κ source tape).2.trans (prior κ source tape)⟩

theorem vertex_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertex κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  have outputs (tape : Bits) : ((vertex κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst=
      AddressedPairedVertex.tapeOutput n κ source tape := by
    rw [(vertex_refines κ source tape).1]
    rfl
  rw [funext outputs]
  exact AddressedPairedVertex.fairTape κ D source parsed

theorem edge_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edge κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  have outputs (tape : Bits) : ((edge κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst=
      AddressedPairedEdge.tapeOutput n κ source tape := by
    rw [(edge_refines κ source tape).1]
    rfl
  rw [funext outputs]
  exact AddressedPairedEdge.fairTape κ D source parsed

end DirectedFlowCutGap.AddressedSharedPairedWires
