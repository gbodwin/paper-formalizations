import ClaimFlowVertex
import PreparedExtractionPlan
import GreedyShortcuts.ChainCoverGreedyInput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths ChainUnion ChainCover Transport
open LinearDistancePreservers.ConsistentTiebreaking

def markedOwnerAddress (owners v : ℕ) : ℕ := owners+4*v+3

def ownerMarks {n k : ℕ} (owners : ℕ) (mem : ℕ → ℕ) (i : Fin k) (vertices : List (Fin n)) :
    List (Fin n) :=
  vertices.filter (fun v => mem (markedOwnerAddress owners v.val) = i.val+1)

private theorem compactMark_eq {n : ℕ} (x : Fin (4*n+2)) (v : Fin n) :
    compactMark n x = some v ↔ x=compactIndex n (Vertex.mark v) := by
  obtain ⟨a,rfl⟩ := (compactIndex_bijective n).2 x
  rw [compactMark_index,Vertex.asMark_eq_some,(compactIndex_injective n).eq_iff]

private theorem ownerMarks_iff {n k h : ℕ} {layout : CoverTransportLayout} {mem : ℕ → ℕ}
    {s : Transport.State (4*n+2) k h} (hOwn : FlowOwnersAt layout mem s)
    (i : Fin k) (v : Fin n) :
    v∈ownerMarks layout.owners mem i (List.finRange n) ↔
      v∈(s.history i).reverse.filterMap (compactMark n) := by
  have hVal : (compactIndex n (Vertex.mark v)).val = 4*v.val+3 := by
    change 1+4*v.val+2=4*v.val+3
    omega
  simp only [ownerMarks,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    List.mem_filterMap,compactMark_eq,List.mem_reverse,exists_eq_right]
  have h := hOwn.history (compactIndex n (Vertex.mark v)) i
  rw [hVal] at h
  simpa only [markedOwnerAddress,Nat.add_assoc] using h

private theorem compactReachable_le {n : ℕ} {G : Fin n → Fin n → Prop}
    (hTop : ∀ u v, G u v → u<v) {u v : Fin n} (h : Reachable G u v) : u≤v := by
  obtain ⟨q,hq⟩ := h
  induction q with
  | nil => exact le_rfl
  | @cons a b t ha q ih =>
    obtain ⟨he,hq⟩ := (allowed_cons G ha q).mp hq
    exact (hTop a b he).le.trans (ih hq)

/-- The owner table determines the extracted marked lists in compact
topological order. -/
theorem flowOwnerCover_realizes {n k h : ℕ} {layout : CoverTransportLayout} {mem : ℕ → ℕ}
    {s : Transport.State (4*n+2) k h} {G : Fin n → Fin n → Prop} {f : Flow G k k}
    (hOwn : FlowOwnersAt layout mem s) (X : Extraction f)
    (hTop : ∀ u v, G u v → u<v)
    (hMark : ∀ i : Fin k, (s.history i).reverse.filterMap (compactMark n) = markedVertices (X.family i)) :
    ∀ i : Fin k, ownerMarks layout.owners mem i (List.finRange n) = markedVertices (X.family i) := by
  intro i
  let a := ownerMarks layout.owners mem i (List.finRange n)
  let b := markedVertices (X.family i)
  have ha : a.Pairwise (·<·) := (List.pairwise_lt_finRange n).filter _
  have hb : b.Pairwise (·<·) := by
    rw [List.pairwise_iff_getElem]
    intro j l hj hl hjl
    let C := X.output i
    let u : Fin C.length := ⟨j,hj⟩
    let v : Fin C.length := ⟨l,hl⟩
    exact lt_of_le_of_ne (compactReachable_le hTop (C.forward u v hjl))
      (fun e => (Nat.ne_of_lt hjl) (congrArg Fin.val (C.injective e)))
  have hp : a.Perm b := (List.perm_ext_iff_of_nodup (ha.imp ne_of_lt) (hb.imp ne_of_lt)).mpr (fun v => by
    change v∈ownerMarks layout.owners mem i (List.finRange n) ↔ v∈markedVertices (X.family i)
    rw [← hMark i]
    exact ownerMarks_iff hOwn i v)
  exact hp.eq_of_pairwise' (ha.imp le_of_lt) (hb.imp le_of_lt)

/-- The owner array of a complete sweep of the actual decoded optimum
represents a cover of the ambient graph, with the original path guarantee. -/
theorem decodedOwnerCover_realizes {p : Prepared} {records : List (ℕ × ℕ)} {total ell h : ℕ}
    {layout : CoverTransportLayout} {mem : ℕ → ℕ}
    {s : Transport.State (4*p.labels.size+2) (min ell p.labels.size) h}
    {f : Flow p.graph (min ell p.labels.size) (min ell p.labels.size)}
    (hp : p.Matches records)
    (hRange : ∀ e ∈ records, e.1 < total ∧ e.2 < total) (hEll : 0 < ell) (hTotal : ell ≤ total)
    (hOwn : FlowOwnersAt layout mem s) (hOptimal : f.IsMinCost) (X : Extraction f)
    (hMark : ∀ i : Fin (min ell p.labels.size),
      (s.history i).reverse.filterMap (compactMark p.labels.size) = markedVertices (X.family i)) :
    let k := min ell p.labels.size
    let chains := Vector.ofFn (fun i : Fin k =>
      (ownerMarks layout.owners mem i (List.finRange p.labels.size)).map p.label)
    (⟨k,chains⟩ : DecodedCover).Realizes records total ell := by
  let k := min ell p.labels.size
  have hC (u v : Fin p.labels.size) (q : DWalk u v) (hq : Allowed p.graph q) :
      (q.support.toFinset \ coveredVertices X.output).card ≤ p.labels.size/k := by
    by_cases hpos : 0 < k
    · simpa only [Fintype.card_fin] using optimum_cover (Prepared.acyclic hp) hpos hOptimal X q hq
    · have he : p.labels.size=0 := by dsimp only [k] at hpos; omega
      have hu := u.isLt
      omega
  have hm := flowOwnerCover_realizes hOwn X hp.forward hMark
  obtain ⟨A,hD,hLabels,hPaths⟩ :=
    liftPreparedCover records total ell hp (fun a b h => hRange (a,b) h) hEll hTotal X.output X.output_disjoint hC
  refine ⟨min_le_left _ _,A,hD,?_,hPaths⟩
  intro i
  simp only [Vector.getElem_ofFn,hm,← hLabels i]
  change (markedVertices (X.family i)).map p.label =
    List.ofFn (p.label ∘ (markedVertices (X.family i)).get)
  rw [← List.map_ofFn,List.ofFn_get]

end GreedyShortcuts.ChainCoverFlow.SparseInput
