import GreedyShortcuts.ChainCoverPrepareInput
import GreedyShortcuts.ChainCoverDictionaryWork

/-! Count the tree dispatches in the two original sparse label-table
builders, retaining their exact arrays and dictionary indices. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DictionaryWork

private def dispatchBound (size : ℕ) : ℕ := 3 * Nat.log2 (size + 1) + 3

private theorem dispatchBound_mono {a b : ℕ} (h : a ≤ b) : dispatchBound a ≤ dispatchBound b := by
  have hl : Nat.log2 (a + 1) ≤ Nat.log2 (b + 1) :=
    (Nat.le_log2 (Nat.succ_ne_zero b)).2
      ((Nat.log2_self_le (Nat.succ_ne_zero a)).trans (Nat.add_le_add_right h 1))
  unfold dispatchBound
  omega

namespace LabelTable

/-- The actual record operation uses a lookup and an insertion only on a
previously unrecorded label. Charge the two traversals separately. -/
def recordCounted (t : LabelTable) (v : ℕ) : LabelTable × ℕ :=
  let (found, work) := lookupCounted t.index.inner.inner v
  if found.isSome then (t, work)
  else
    let (index, more) := mapInsertCounted t.index v t.vertices.size
    (⟨t.vertices.push v,index⟩,work + more)

theorem recordCounted_spec (t : LabelTable) (v : ℕ) :
    (t.recordCounted v).1 = t.record v ∧
      (t.recordCounted v).2 ≤ 2 * (3 * Nat.log2 (t.index.size + 1) + 3) := by
  have hl := treeMap_lookup t.index v
  have hl_eq : (lookupCounted t.index.inner.inner v).1 = t.index[v]? := hl.1
  have hi := mapInsertCounted_spec t.index v t.vertices.size
  unfold recordCounted record
  dsimp only
  rw [hl_eq]
  split
  · exact ⟨rfl,by have h := hl.2; omega⟩
  · exact ⟨by rw [hi.1],by have h := hl.2; have h' := hi.2; omega⟩

private theorem record_size (t : LabelTable) (v : ℕ) : (t.record v).index.size ≤ t.index.size + 1 := by
  unfold record
  split
  · omega
  · exact Std.TreeMap.size_insert_le

private theorem index_size_after (labels : List ℕ) (t : LabelTable) :
    (labels.foldl record t).index.size ≤ t.index.size + labels.length := by
  induction labels generalizing t with
  | nil => simp
  | cons v vs ih =>
    have hr := record_size t v
    have hs := ih (t.record v)
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem ofLabels_index_size_le (labels : List ℕ) : (ofLabels labels).index.size ≤ labels.length := by
  simpa [ofLabels,empty,Std.TreeMap.size_emptyc] using index_size_after labels empty

private def recordListCounted : List ℕ → LabelTable → LabelTable × ℕ
  | [],t => (t,0)
  | v::vs,t =>
    let (next, work) := t.recordCounted v
    let (out, more) := recordListCounted vs next
    (out,work+more)

private theorem recordListCounted_spec (vs : List ℕ) (t : LabelTable) (cap : ℕ)
    (hcap : t.index.size + vs.length ≤ cap) :
    (recordListCounted vs t).1 = vs.foldl record t ∧
      (recordListCounted vs t).2 ≤ vs.length * (2 * dispatchBound cap) := by
  induction vs generalizing t with
  | nil => simp [recordListCounted]
  | cons v vs ih =>
    have hr := t.recordCounted_spec v
    have hsize := record_size t v
    have hstep : (t.record v).index.size + vs.length ≤ cap := by simp at hcap; omega
    have hbudget : dispatchBound t.index.size ≤ dispatchBound cap :=
      dispatchBound_mono (by omega)
    have hlocal : (t.recordCounted v).2 ≤ 2 * dispatchBound cap :=
      hr.2.trans (Nat.mul_le_mul_left 2 hbudget)
    have hrest := ih (t.record v) hstep
    change (recordListCounted vs (t.recordCounted v).1).1 = _ ∧
      (t.recordCounted v).2 + (recordListCounted vs (t.recordCounted v).1).2 ≤ _
    rw [hr.1]
    refine ⟨hrest.1,?_⟩
    calc
      _ ≤ 2 * dispatchBound cap + vs.length * (2 * dispatchBound cap) :=
        Nat.add_le_add hlocal hrest.2
      _ = (v::vs).length * (2 * dispatchBound cap) := by simp [Nat.add_mul,Nat.add_comm]

/-- Count dictionary dispatches while rebuilding labels in the already
computed topological order. -/
def ofLabelsCounted (labels : List ℕ) : LabelTable × ℕ :=
  recordListCounted labels empty

theorem ofLabelsCounted_spec (labels : List ℕ) :
    (ofLabelsCounted labels).1 = ofLabels labels ∧
      (ofLabelsCounted labels).2 ≤ 2 * labels.length * (3 * Nat.log2 (labels.length + 1) + 3) := by
  have h := recordListCounted_spec labels empty labels.length (by simp [empty,Std.TreeMap.size_emptyc])
  simpa [ofLabelsCounted,ofLabels,dispatchBound,Nat.mul_left_comm,Nat.mul_assoc] using h

private def endpoints (edges : List (ℕ × ℕ)) : List ℕ :=
  edges.flatMap fun e => [e.1,e.2]

private theorem endpoints_length (edges : List (ℕ × ℕ)) : (endpoints edges).length = 2 * edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons] at ih ⊢
    omega

private theorem fold_endpoints (edges : List (ℕ × ℕ)) (t : LabelTable) :
    (endpoints edges).foldl record t = edges.foldl addEdge t := by
  induction edges generalizing t with
  | nil => rfl
  | cons e es ih =>
    change (endpoints es).foldl record ((t.record e.1).record e.2) = es.foldl addEdge (t.addEdge e)
    exact ih _

theorem ofEdges_index_size_le (edges : List (ℕ × ℕ)) : (ofEdges edges).index.size ≤ 2 * edges.length := by
  simpa [ofLabels,ofEdges,fold_endpoints,endpoints_length] using ofLabels_index_size_le (endpoints edges)

/-- The first table visits the two endpoint labels in the same order as
`ofEdges`. The counter counts tree dispatches in that sequence of calls. -/
def ofEdgesCounted (edges : List (ℕ × ℕ)) : LabelTable × ℕ :=
  ofLabelsCounted (endpoints edges)

theorem ofEdgesCounted_spec (edges : List (ℕ × ℕ)) :
    (ofEdgesCounted edges).1 = ofEdges edges ∧
      (ofEdgesCounted edges).2 ≤ 4 * edges.length * (3 * Nat.log2 (2 * edges.length + 1) + 3) := by
  have hl := ofLabelsCounted_spec (endpoints edges)
  refine ⟨hl.1.trans (fold_endpoints edges empty),?_⟩
  rw [endpoints_length] at hl
  simpa only [ofEdgesCounted,← Nat.mul_assoc] using hl.2

private def positionCounted (t : LabelTable) (v : ℕ) : Option (Fin t.vertices.size) × ℕ :=
  let (found, work) := lookupCounted t.index.inner.inner v
  let position := match found with
    | none => none
    | some i => if hi : i < t.vertices.size then some ⟨i,hi⟩ else none
  (position,work)

private theorem positionCounted_spec (t : LabelTable) (v : ℕ) :
    (t.positionCounted v).1 = t.position v ∧ (t.positionCounted v).2 ≤ dispatchBound t.index.size := by
  have hl := treeMap_lookup t.index v
  have hl_eq : (lookupCounted t.index.inner.inner v).1 = t.index[v]? := hl.1
  refine ⟨?_,hl.2⟩
  simp only [positionCounted,position,hl_eq]
  rfl

private def encodeCounted (t : LabelTable) (e : ℕ × ℕ) :
    Option (Fin t.vertices.size × Fin t.vertices.size) × ℕ :=
  let (first, work) := t.positionCounted e.1
  match first with
  | none => (none,work)
  | some i =>
    let (second, more) := t.positionCounted e.2
    (second.map (fun j => (i,j)),work+more)

private theorem encodeCounted_spec (t : LabelTable) (e : ℕ × ℕ) :
    (t.encodeCounted e).1 = t.encodeFin e ∧ (t.encodeCounted e).2 ≤ 2 * dispatchBound t.index.size := by
  have hfirst := t.positionCounted_spec e.1
  have hsecond := t.positionCounted_spec e.2
  unfold encodeCounted encodeFin
  dsimp only
  rw [hfirst.1,hsecond.1]
  cases h : t.position e.1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (t.positionCounted e.1).2 ≤ _
    omega
  | some i =>
    refine ⟨?_,?_⟩
    · cases t.position e.2 <;> rfl
    · change (t.positionCounted e.1).2 + (t.positionCounted e.2).2 ≤ _
      omega

/-- Both relabelling passes visit each edge record and use at most two
lookups. A failed first lookup skips the second. -/
def boundedEdgesCounted (t : LabelTable) : List (ℕ × ℕ) →
    List (Fin t.vertices.size × Fin t.vertices.size) × ℕ
  | [] => ([],0)
  | e::es =>
    let (row, work) := t.encodeCounted e
    let (rows, more) := t.boundedEdgesCounted es
    (row.toList ++ rows,work+more)

theorem boundedEdgesCounted_spec (t : LabelTable) (edges : List (ℕ × ℕ)) :
    (t.boundedEdgesCounted edges).1 = t.boundedEdges edges ∧
      (t.boundedEdgesCounted edges).2 ≤ 2 * edges.length * (3 * Nat.log2 (t.index.size + 1) + 3) := by
  induction edges with
  | nil => simp [boundedEdgesCounted,boundedEdges]
  | cons e es ih =>
    have he := t.encodeCounted_spec e
    constructor
    · simp only [boundedEdgesCounted,he.1,ih.1,boundedEdges,List.filterMap_cons]
      cases t.encodeFin e <;> rfl
    · change (t.encodeCounted e).2 + (t.boundedEdgesCounted es).2 ≤ _
      have hk : (t.encodeCounted e).2 ≤ 2 * (3 * Nat.log2 (t.index.size + 1) + 3) := he.2
      calc
        _ ≤ 2 * (3 * Nat.log2 (t.index.size + 1) + 3) +
            2 * es.length * (3 * Nat.log2 (t.index.size + 1) + 3) := Nat.add_le_add hk ih.2
        _ = _ := by simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one]; ac_rfl

end LabelTable

open Std.DTreeMap.Internal

private def setInsertCounted {α : Type*} {cmp : α → α → Ordering} (t : Std.TreeSet α cmp) (a : α) :
    Std.TreeSet α cmp × ℕ :=
  letI : Ord α := ⟨cmp⟩
  let work := insertIfNewCounted t.inner.inner.inner a ()
  let next : Std.TreeSet α cmp := ⟨⟨⟨work.1,by
    have he : work.1 = (t.insert a).inner.inner.inner :=
      (insertIfNewCounted_spec _ t.inner.inner.wf.balanced _ _).1
    rw [he]
    exact (t.insert a).inner.inner.wf⟩⟩⟩
  (next,work.2)

private theorem rawSet_injective {α : Type*} {cmp : α → α → Ordering} :
    Function.Injective (fun t : Std.TreeSet α cmp => t.inner.inner.inner) := by
  rintro ⟨⟨⟨a,ha⟩⟩⟩ ⟨⟨⟨b,hb⟩⟩⟩ h
  cases h
  rfl

private theorem setInsertCounted_spec {α : Type*} {cmp : α → α → Ordering}
    (t : Std.TreeSet α cmp) (a : α) :
    (setInsertCounted t a).1 = t.insert a ∧
      (setInsertCounted t a).2 ≤ 2 * dispatchBound t.size := by
  let : Ord α := ⟨cmp⟩
  have h := insertIfNewCounted_spec t.inner.inner.inner t.inner.inner.wf.balanced a ()
  exact ⟨rawSet_injective h.1,h.2⟩

private def insertListCounted {α : Type*} {cmp : α → α → Ordering} :
    List α → Std.TreeSet α cmp → Std.TreeSet α cmp × ℕ
  | [],t => (t,0)
  | a::as,t =>
    let (next,work) := setInsertCounted t a
    let (out,more) := insertListCounted as next
    (out,work+more)

private theorem insertListCounted_spec {α : Type*} {cmp : α → α → Ordering}
    (xs : List α) (t : Std.TreeSet α cmp) (cap : ℕ) (hcap : t.size + xs.length ≤ cap) :
    (insertListCounted xs t).1 = xs.foldl Std.TreeSet.insert t ∧
      (insertListCounted xs t).2 ≤ xs.length * (2 * dispatchBound cap) := by
  let : Ord α := ⟨cmp⟩
  induction xs generalizing t with
  | nil => simp [insertListCounted]
  | cons a as ih =>
    have hi := setInsertCounted_spec t a
    have hsize : (t.insert a).size ≤ t.size + 1 := by
      change (@Impl.insertIfNew α (fun _ => Unit) ⟨cmp⟩ a () t.inner.inner.inner
        t.inner.inner.wf.balanced).impl.size ≤ _
      exact (Impl.insertIfNew a () t.inner.inner.inner t.inner.inner.wf.balanced).size_impl_le_ub
    have hstep : (t.insert a).size + as.length ≤ cap := by simp at hcap; omega
    have hlocal : (setInsertCounted t a).2 ≤ 2 * dispatchBound cap :=
      hi.2.trans (Nat.mul_le_mul_left 2 (dispatchBound_mono (by omega)))
    have hrest := ih (t.insert a) hstep
    change (insertListCounted as (setInsertCounted t a).1).1 = _ ∧
      (setInsertCounted t a).2 + (insertListCounted as (setInsertCounted t a).1).2 ≤ _
    rw [hi.1]
    refine ⟨hrest.1,?_⟩
    calc
      _ ≤ 2 * dispatchBound cap + as.length * (2 * dispatchBound cap) :=
        Nat.add_le_add hlocal hrest.2
      _ = (a::as).length * (2 * dispatchBound cap) := by simp [Nat.add_mul,Nat.add_comm]

private theorem set_insertMany_eq_foldl {α : Type*} {cmp : α → α → Ordering}
    (xs : List α) (t : Std.TreeSet α cmp) :
    t.insertMany xs = xs.foldl Std.TreeSet.insert t := by
  let : Ord α := ⟨cmp⟩
  apply rawSet_injective
  change (Impl.Const.insertManyIfNewUnit t.inner.inner.inner xs t.inner.inner.wf.balanced).val = _
  rw [Impl.Const.insertManyIfNewUnit_eq_foldl]
  induction xs generalizing t with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    have he : t.inner.inner.inner.insertIfNew! a () = (t.insert a).inner.inner.inner :=
      (Impl.insertIfNew_eq_insertIfNew! (h := t.inner.inner.wf.balanced)).symm
    rw [he]
    exact ih _

private abbrev recordCompare : (ℕ × ℕ) → (ℕ × ℕ) → Ordering :=
  compareLex (compareOn Prod.fst) (compareOn Prod.snd)

/-- Count the dictionary dispatches of the original strict-record
deduplication pass. The returned sorted strict list is unchanged. -/
def strictRecordsCounted (records : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ :=
  let (t,work) := insertListCounted (records.filter fun e => e.1 != e.2)
    (∅ : Std.TreeSet (ℕ × ℕ) recordCompare)
  (t.toList,work)

theorem strictRecordsCounted_spec (records : List (ℕ × ℕ)) :
    (strictRecordsCounted records).1 = strictRecords records ∧
      (strictRecordsCounted records).2 ≤ 2 * records.length * (3 * Nat.log2 (records.length + 1) + 3) := by
  let t : Std.TreeSet (ℕ × ℕ) recordCompare := ∅
  let xs := records.filter (fun e => e.1 != e.2)
  have hlen : xs.length ≤ records.length := List.length_filter_le _ _
  have hcap : t.size + xs.length ≤ records.length := by simpa [t,Std.TreeSet.size_emptyc] using hlen
  have h := insertListCounted_spec xs t records.length hcap
  change ((insertListCounted xs t).1.toList = (t.insertMany xs).toList) ∧ _
  refine ⟨congrArg Std.TreeSet.toList (h.1.trans (set_insertMany_eq_foldl xs t).symm),?_⟩
  have hwork := h.2.trans (Nat.mul_le_mul_right _ hlen)
  simpa [strictRecordsCounted,xs,t,dispatchBound,Nat.mul_left_comm,Nat.mul_assoc] using hwork

/-- Run the original sparse preparation with a separate counter for
dictionary dispatches. The worklist is the original topological routine. -/
def prepareDictionaryCounted (records : List (ℕ × ℕ)) : Option Prepared × ℕ :=
  let (clean, dedupWork) := strictRecordsCounted records
  let (base, indexWork) := LabelTable.ofEdgesCounted clean
  let (edges, encodeWork) := base.boundedEdgesCounted clean
  let work := dedupWork+indexWork+encodeWork
  match Topological.order edges with
  | none => (none,work)
  | some order =>
    let (table, relabelWork) := LabelTable.ofLabelsCounted (order.map base.label)
    let (finalEdges, finalWork) := table.boundedEdgesCounted clean
    (some ⟨table.vertices,finalEdges⟩,work+relabelWork+finalWork)

private theorem prepareDictionaryCounted_eq (records : List (ℕ × ℕ)) :
    prepareDictionaryCounted records =
      let clean := strictRecords records
      let base := LabelTable.ofEdges clean
      let work := (strictRecordsCounted records).2 + (LabelTable.ofEdgesCounted clean).2 +
        (base.boundedEdgesCounted clean).2
      match Topological.order (base.boundedEdges clean) with
      | none => (none,work)
      | some order =>
        let labels := order.map base.label
        let table := LabelTable.ofLabels labels
        (some ⟨table.vertices,table.boundedEdges clean⟩,
          work + (LabelTable.ofLabelsCounted labels).2 + (table.boundedEdgesCounted clean).2) := by
  let clean := strictRecords records
  let base := LabelTable.ofEdges clean
  unfold prepareDictionaryCounted
  rcases hclean : strictRecordsCounted records with ⟨kept,w0⟩
  have hkept : kept = clean := by simpa only [hclean] using (strictRecordsCounted_spec records).1
  subst kept
  dsimp only
  rcases hbase : LabelTable.ofEdgesCounted clean with ⟨mapped,w1⟩
  have hmapped : mapped = base := by simpa only [hbase] using (LabelTable.ofEdgesCounted_spec clean).1
  subst mapped
  change (let (edges, w2) := base.boundedEdgesCounted clean
          match Topological.order edges with
          | none => (none,w0+w1+w2)
          | some order =>
            let (table, w3) := LabelTable.ofLabelsCounted (order.map base.label)
            let (finalEdges, w4) := table.boundedEdgesCounted clean
            (some (Prepared.mk table.vertices finalEdges),w0+w1+w2+w3+w4)) = _
  rcases hrows : base.boundedEdgesCounted clean with ⟨rows,w2⟩
  have hrows_eq : rows = base.boundedEdges clean := by
    simpa only [hrows] using (LabelTable.boundedEdgesCounted_spec base clean).1
  subst rows
  dsimp only
  cases Topological.order (base.boundedEdges clean) with
  | none => rfl
  | some order =>
    let labels := order.map base.label
    let arranged := LabelTable.ofLabels labels
    change (let (table, w3) := LabelTable.ofLabelsCounted labels
            let (finalEdges, w4) := table.boundedEdgesCounted clean
            (some (Prepared.mk table.vertices finalEdges),w0+w1+w2+w3+w4)) =
      (some (Prepared.mk arranged.vertices (arranged.boundedEdges clean)),
        w0+w1+w2+(LabelTable.ofLabelsCounted labels).2+(arranged.boundedEdgesCounted clean).2)
    rcases ht : LabelTable.ofLabelsCounted labels with ⟨table,w3⟩
    have htable : table = arranged := by
      simpa only [ht] using (LabelTable.ofLabelsCounted_spec labels).1
    subst table
    dsimp only
    rcases hd : arranged.boundedEdgesCounted clean with ⟨finalEdges,w4⟩
    have hfinal : finalEdges = arranged.boundedEdges clean := by
      simpa only [hd] using (LabelTable.boundedEdgesCounted_spec arranged clean).1
    subst finalEdges
    rfl

theorem prepareDictionaryCounted_fst (records : List (ℕ × ℕ)) :
    (prepareDictionaryCounted records).1 = prepare records := by
  rw [prepareDictionaryCounted_eq]
  unfold prepare
  dsimp only
  split <;> simp_all
  rfl

theorem prepareDictionaryCounted_budget (records : List (ℕ × ℕ)) :
    (prepareDictionaryCounted records).2 ≤
      14 * records.length * (3 * Nat.log2 (2 * records.length + 1) + 3) := by
  let clean := strictRecords records
  let base := LabelTable.ofEdges clean
  let K := dispatchBound (2 * records.length)
  let wDedup := (strictRecordsCounted records).2
  let wIndex := (LabelTable.ofEdgesCounted clean).2
  let wEncode := (base.boundedEdgesCounted clean).2
  have hm : clean.length ≤ records.length := strictRecords_length_le records
  have hN : base.vertices.size ≤ 2 * records.length :=
    (LabelTable.ofEdges_size_le clean).trans (Nat.mul_le_mul_left _ hm)
  have hDedup : wDedup ≤ 2 * records.length * K :=
    (strictRecordsCounted_spec records).2.trans (Nat.mul_le_mul_left _ (dispatchBound_mono (by omega)))
  have hIndex : wIndex ≤ 4 * records.length * K :=
    (LabelTable.ofEdgesCounted_spec clean).2.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hm) (dispatchBound_mono (Nat.mul_le_mul_left _ hm)))
  have hEncode : wEncode ≤ 2 * records.length * K :=
    (LabelTable.boundedEdgesCounted_spec base clean).2.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hm) (dispatchBound_mono
        ((LabelTable.ofEdges_index_size_le clean).trans (Nat.mul_le_mul_left _ hm))))
  change _ ≤ 14 * records.length * K
  rw [prepareDictionaryCounted_eq]
  dsimp only
  split
  · change wDedup+wIndex+wEncode ≤ 14 * records.length * K
    simp only [Nat.mul_assoc] at *
    omega
  · rename_i order hOrder
    let labels := order.map base.label
    let table := LabelTable.ofLabels labels
    obtain ⟨hn,hall,_⟩ := Topological.order_sound hOrder
    have hl : labels.length ≤ 2 * records.length := by
      have hset : order.toFinset = Finset.univ := by
        ext i
        simp [hall i]
      have hlen : order.length = base.vertices.size := by
        rw [← List.toFinset_card_of_nodup hn,hset,Finset.card_univ,Fintype.card_fin]
      change (order.map base.label).length ≤ 2 * records.length
      rw [List.length_map,hlen]
      exact hN
    have hRelabel : (LabelTable.ofLabelsCounted labels).2 ≤ 4 * records.length * K :=
      (LabelTable.ofLabelsCounted_spec labels).2.trans (Nat.mul_le_mul
        (by omega) (dispatchBound_mono hl))
    have hFinal : (table.boundedEdgesCounted clean).2 ≤ 2 * records.length * K :=
      (LabelTable.boundedEdgesCounted_spec table clean).2.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hm) (dispatchBound_mono ((LabelTable.ofLabels_index_size_le labels).trans hl)))
    change wDedup+wIndex+wEncode+(LabelTable.ofLabelsCounted labels).2+
      (table.boundedEdgesCounted clean).2 ≤ 14 * records.length * K
    simp only [Nat.mul_assoc] at *
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
