import LightEFTSpanners.CorrectedTapeScan

/-! Materialize an unordered membership mask from endpoint records.
Use zero-weight distance tests to discover forest components without
a connectivity oracle. Repeated endpoints and loops are permitted in
the record representation. The simple graph removes loops. -/
namespace LightEFTSpanners.Raw.Binary
open Hosts StoredEdgeComponent StoredCanonicalComponents StoredDiscoveredHosts
open StoredVertexPairs StoredComponentHostFilter
variable {n b : ℕ}

def fromPairs (es : Edges n) : Mask n :=
  grid fun e => es.any fun p => decide (s(p.1,p.2) = e)

theorem fromPairs_eq (es : Edges n) : fromPairs es = flags (StoredSample.edgeSet es) := by
  unfold fromPairs flags
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [StoredSample.edgeSet]

def zeroGraph (es : Edges n) : Matrix n :=
  let t := fromPairs es
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if get t u v && decide (u ≠ v) then some (0,1) else none

theorem zeroGraph_eq (es : Edges n) :
    zeroGraph es = matrix (ExecutableVoting.graph (StoredSample.edgeSet es)) (fun _ => 0) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [zeroGraph,fromPairs_eq,flags,get_grid,matrix,Vector.getElem_ofFn,
    Bool.and_eq_true,decide_eq_true_eq]
  rfl

def discover (b : ℕ) (M : Matrix n) (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => (short (width n b) M r v (0,1)).1

theorem discover_eq (hb : 0 < b) (es : Edges n) (r : Fin n) :
    discover b (zeroGraph es) r = vertices es r := by
  rw [discover,zeroGraph_eq,vertices]
  apply List.filter_congr
  intro v _
  exact (short_spec (ExecutableVoting.graph (StoredSample.edgeSet es)) (fun _ => 0)
    (fun _ => Fits.zero.widen hb) r v 0).1

def tableFor (es : Edges n) (vs : List (Fin n)) : Tables n :=
  ⟨fromPairs (typedPairs vs vs), fromPairs (typedValue vs es)⟩

def forRoot (b : ℕ) (es : Edges n) (M : Matrix n) (r : Fin n) :
    Option (Fin n × Tables n) :=
  let vs := discover b M r
  if StoredVertexMinimum.value (vs.map Fin.val) r.val = r.val then
    some (r,tableFor es vs) else none

def localTables (b : ℕ) (es : Edges n) :=
  let M := zeroGraph es
  (List.finRange n).filterMap (forRoot b es M)

theorem localTables_eq (hb : 0 < b) (es : Edges n) :
    localTables b es = (roots es).map fun r => (r,tableFor es (vertices es r)) := by
  suffices ∀ l : List (Fin n), l.filterMap (forRoot b es (zeroGraph es)) =
      (l.filter fun r => decide (representative es r = r)).map
        (fun r => (r,tableFor es (vertices es r))) from this _
  intro l
  induction l with
  | nil => rfl
  | cons r rs ih =>
    have he : StoredVertexMinimum.value ((vertices es r).map Fin.val) r.val = r.val ↔
        representative es r = r := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    rw [List.filterMap_cons,List.filter_cons,forRoot,discover_eq hb]
    by_cases hh : representative es r = r
    · simp only [he,hh,ite_true,decide_true,List.map_cons,ih]
    · simp only [he,hh,ite_false,decide_false,Bool.false_eq_true,ih]

/-- Each scan pays for two endpoint comparisons in either orientation,
a read, a Boolean update and loop control. The local table fee includes
two membership tests per forest record and the whole vertex square. -/
def maskSlots (n l : ℕ) := 1+n*(2+n*(4+8*l))

def rootSlots (n l : ℕ) :=
  12+n*(CorrectedRuntime.distanceBudget n+12)+l*(2*n+12)+8*n*n+
    maskSlots n (n*n)+maskSlots n l

def forestSlots (n l : ℕ) := maskSlots n l+8*n*n+4+n*(rootSlots n l+4)

theorem table_sizes (es : Edges n) (r : Fin n) :
    (typedPairs (vertices es r) (vertices es r)).length ≤ n*n ∧
    (typedValue (vertices es r) es).length ≤ es.length := by
  have h : (vertices es r).length ≤ n := by
    simpa only [vertices,List.length_finRange] using
      (List.length_filter_le (StoredReachability.test
        (ExecutableVoting.graph (StoredSample.edgeSet es)) r) (List.finRange n))
  refine ⟨?_,List.length_filter_le _ _⟩
  simp [typedPairs,List.length_flatMap]
  exact Nat.mul_le_mul h h

end LightEFTSpanners.Raw.Binary
