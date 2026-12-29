import GreedyShortcuts.CanonicalSegments
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

/-! Compact indices and their inverse for a sparse list of edge records. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

structure LabelTable where
  vertices : Array ℕ
  index : Std.TreeMap ℕ ℕ

namespace LabelTable

def empty : LabelTable := ⟨#[],∅⟩

/-- Add a label's first occurrence without scanning previously seen labels. -/
def record (t : LabelTable) (v : ℕ) : LabelTable :=
  if t.index[v]?.isSome then t
  else
    let position := t.vertices.size
    let index := t.index.insert v position
    ⟨t.vertices.push v,index⟩

def Consistent (t : LabelTable) : Prop :=
  ∀ (v i : ℕ), t.vertices[i]? = some v ↔ t.index[v]? = some i

theorem empty_consistent : empty.Consistent := by
  intro v i
  simp [empty]

theorem record_consistent {t : LabelTable} (ht : t.Consistent) (v : ℕ) :
    (t.record v).Consistent := by
  have hb : t.vertices[t.vertices.size]? = none := Array.getElem?_eq_none_iff.mpr (Nat.le_refl _)
  cases hlook : t.index[v]? with
  | some j => simpa [record,hlook] using ht
  | none =>
    intro w i
    simp only [record,hlook,Option.isSome_none,Bool.false_eq_true,ite_false]
    simp only [Array.getElem?_push,Std.TreeMap.getElem?_insert,Nat.compare_eq_eq]
    by_cases h : w = v
    · subst w
      rw [hlook]
      by_cases hi : i = t.vertices.size
      · simp [hi]
      · have hnot : t.vertices[i]? ≠ some v := fun h => by simpa [hlook] using (ht v i).mp h
        simp [hi,Ne.symm hi,hnot]
    · by_cases hi : i = t.vertices.size
      · have hnot : t.index[w]? ≠ some t.vertices.size := by
          intro hm
          rw [← ht w t.vertices.size,hb] at hm
          contradiction
        simp [hi,Ne.symm h,hnot]
      · simpa only [ite_eq_right hi,ite_eq_right (Ne.symm h)] using ht w i

theorem record_present (t : LabelTable) (v w : ℕ) :
    (t.record v).index[w]?.isSome ↔ w = v ∨ t.index[w]?.isSome := by
  cases hv : t.index[v]? with
  | some j =>
    simp only [record,hv,Option.isSome_some,ite_true]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · simp [hv]
      · exact h
  | none =>
    simp only [record,hv,Option.isSome_none,Bool.false_eq_true,ite_false]
    simp only [Std.TreeMap.getElem?_insert,Nat.compare_eq_eq]
    by_cases h : w = v
    · simp [h]
    · simp [h,Ne.symm h]

/-- Both endpoints of each strict record enter the inverse table. -/
def addEdge (t : LabelTable) (e : ℕ × ℕ) : LabelTable :=
  (t.record e.1).record e.2

def ofEdges (edges : List (ℕ × ℕ)) : LabelTable :=
  edges.foldl addEdge empty

private theorem fold_consistent (edges : List (ℕ × ℕ)) (t : LabelTable) (ht : t.Consistent) :
    (edges.foldl addEdge t).Consistent := by
  induction edges generalizing t with
  | nil => exact ht
  | cons e es ih => exact ih (t.addEdge e) (record_consistent (record_consistent ht e.1) e.2)

theorem ofEdges_consistent (edges : List (ℕ × ℕ)) : (ofEdges edges).Consistent :=
  fold_consistent edges empty empty_consistent

private theorem fold_present (edges : List (ℕ × ℕ)) (t : LabelTable) (w : ℕ) :
    (edges.foldl addEdge t).index[w]?.isSome ↔
      t.index[w]?.isSome ∨ ∃ e ∈ edges, w = e.1 ∨ w = e.2 := by
  induction edges generalizing t with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,addEdge,record_present,record_present]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h | h) | ⟨e',he',h⟩)
      · exact Or.inr ⟨e,Or.inl rfl,Or.inr h⟩
      · exact Or.inr ⟨e,Or.inl rfl,Or.inl h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e',Or.inr he',h⟩
    · rintro (h | ⟨e',rfl | he',h | h⟩)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨e',he',Or.inl h⟩
      · exact Or.inr ⟨e',he',Or.inr h⟩

theorem ofEdges_vertex_iff (edges : List (ℕ × ℕ)) (v : ℕ) :
    v ∈ (ofEdges edges).vertices ↔ ∃ e ∈ edges, v = e.1 ∨ v = e.2 := by
  rw [Array.mem_iff_getElem?]
  simp only [ofEdges_consistent edges v _]
  have h : (ofEdges edges).index[v]?.isSome ↔ ∃ i, (ofEdges edges).index[v]? = some i := by
    cases hv : (ofEdges edges).index[v]? <;> simp
  rw [← h]
  simpa [ofEdges,empty] using fold_present edges empty v


private theorem record_size_le (t : LabelTable) (v : ℕ) :
    (t.record v).vertices.size ≤ t.vertices.size+1 := by
  unfold record
  split <;> simp

private theorem fold_size_le (edges : List (ℕ × ℕ)) (t : LabelTable) :
    (edges.foldl addEdge t).vertices.size ≤ t.vertices.size+2*edges.length := by
  induction edges generalizing t with
  | nil => simp
  | cons e es ih =>
    have hs := ih (t.addEdge e)
    have ha := record_size_le t e.1
    have hb := record_size_le (t.record e.1) e.2
    change (es.foldl addEdge (t.addEdge e)).vertices.size ≤
      t.vertices.size+2*(e::es).length
    change (t.addEdge e).vertices.size ≤ (t.record e.1).vertices.size+1 at hb
    simp only [List.length_cons]
    omega

theorem ofEdges_size_le (edges : List (ℕ × ℕ)) :
    (ofEdges edges).vertices.size ≤ 2*edges.length := by
  simpa [ofEdges,empty] using fold_size_le edges empty


/-- The inverse array, restricted to actual compact positions. -/
def label (t : LabelTable) (i : Fin t.vertices.size) : ℕ := t.vertices[i.val]

/-- Return a bounded index for an original label. -/
def position (t : LabelTable) (v : ℕ) : Option (Fin t.vertices.size) :=
  match t.index[v]? with
  | none => none
  | some i => if hi : i < t.vertices.size then some ⟨i,hi⟩ else none

theorem position_eq_some_iff {t : LabelTable} (ht : t.Consistent) (v : ℕ)
    (i : Fin t.vertices.size) : t.position v = some i ↔ t.label i = v := by
  have he : t.index[v]? = some i.val ↔ t.label i = v := by
    rw [← ht v i.val]
    simp [label]
  rw [← he]
  unfold position
  cases h : t.index[v]? with
  | none => simp
  | some j =>
    by_cases hj : j < t.vertices.size
    · simp [hj,Fin.ext_iff]
    · simp only [dite_eq_right hj,reduceCtorEq,Option.some.injEq,false_iff]
      intro hji
      exact hj (hji.symm ▸ i.isLt)

theorem label_injective {t : LabelTable} (ht : t.Consistent) :
    Function.Injective t.label := by
  intro i j hij
  have hi := (position_eq_some_iff ht (t.label j) i).mpr hij
  have hj := (position_eq_some_iff ht (t.label j) j).mpr rfl
  exact Option.some.inj (hi.symm.trans hj)

theorem label_range_iff (t : LabelTable) (v : ℕ) :
    (∃ i : Fin t.vertices.size, t.label i = v) ↔ v ∈ t.vertices := by
  constructor
  · rintro ⟨i,hi⟩
    exact Array.mem_iff_getElem.mpr ⟨i.val,i.isLt,hi⟩
  · intro hv
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hv
    exact ⟨⟨i,hi⟩,he⟩

/-- Encode an edge using bounded endpoint indices. -/
def encodeFin (t : LabelTable) (e : ℕ × ℕ) :
    Option (Fin t.vertices.size × Fin t.vertices.size) := do
  let i ← t.position e.1
  let j ← t.position e.2
  pure (i,j)

theorem encodeFin_iff {t : LabelTable} (ht : t.Consistent) (e : ℕ × ℕ)
    (i j : Fin t.vertices.size) :
    t.encodeFin e = some (i,j) ↔ t.label i = e.1 ∧ t.label j = e.2 := by
  rw [← position_eq_some_iff ht e.1 i,← position_eq_some_iff ht e.2 j]
  cases hu : t.position e.1 <;> cases hv : t.position e.2 <;> simp [encodeFin,hu,hv]

def boundedEdges (t : LabelTable) (edges : List (ℕ × ℕ)) :
    List (Fin t.vertices.size × Fin t.vertices.size) :=
  edges.filterMap t.encodeFin

theorem boundedEdges_iff {t : LabelTable} (ht : t.Consistent) (edges : List (ℕ × ℕ))
    (i j : Fin t.vertices.size) :
    (i,j) ∈ t.boundedEdges edges ↔ (t.label i,t.label j) ∈ edges := by
  simp only [boundedEdges,List.mem_filterMap,encodeFin_iff ht]
  constructor
  · rintro ⟨⟨u,v⟩,hm,hi,hj⟩
    simpa [hi,hj] using hm
  · intro hm
    exact ⟨_,hm,rfl,rfl⟩

theorem boundedEdges_nodup {t : LabelTable} (ht : t.Consistent) {edges : List (ℕ × ℕ)}
    (hN : edges.Nodup) : (t.boundedEdges edges).Nodup := by
  apply hN.filterMap
  rintro a b ⟨i,j⟩ ha hb
  have ha' := (encodeFin_iff ht a i j).mp (Option.mem_def.mp ha)
  have hb' := (encodeFin_iff ht b i j).mp (Option.mem_def.mp hb)
  exact Prod.ext (ha'.1.symm.trans hb'.1) (ha'.2.symm.trans hb'.2)

/-- Assign compact indices following a supplied vertex order. -/
def ofLabels (labels : List ℕ) : LabelTable := labels.foldl record empty

private theorem fold_records_consistent (labels : List ℕ) (t : LabelTable) (ht : t.Consistent) :
    (labels.foldl record t).Consistent := by
  induction labels generalizing t with
  | nil => exact ht
  | cons v rest ih => exact ih _ (record_consistent ht v)

theorem ofLabels_consistent (labels : List ℕ) : (ofLabels labels).Consistent :=
  fold_records_consistent labels empty empty_consistent

private theorem fold_records_vertices (xs : List ℕ) (hn : xs.Nodup) (t : LabelTable)
    (ht : t.Consistent) (hnew : ∀ v ∈ xs, v ∉ t.vertices) :
    (xs.foldl record t).vertices.toList = t.vertices.toList ++ xs := by
  induction xs generalizing t with
  | nil => simp
  | cons x rest ih =>
    have hx : t.index[x]? = none := by
      cases h : t.index[x]? with
      | none => rfl
      | some j => exact (hnew x List.mem_cons_self
          (Array.mem_iff_getElem?.mpr ⟨j,(ht x j).mpr h⟩)).elim
    have hpush : (t.record x).vertices = t.vertices.push x := by simp [record,hx]
    rw [List.foldl_cons,ih (List.nodup_cons.mp hn).2 _ (record_consistent ht x),hpush]
    · simp [List.append_assoc]
    · intro v hv
      rw [hpush,Array.mem_push]
      exact fun hm => hm.elim (hnew v (List.mem_cons_of_mem _ hv))
        (fun he => (List.nodup_cons.mp hn).1 (he ▸ hv))

theorem ofLabels_vertices {xs : List ℕ} (hn : xs.Nodup) :
    (ofLabels xs).vertices.toList = xs := by
  simpa [ofLabels,empty] using fold_records_vertices xs hn empty empty_consistent (by simp [empty])

end LabelTable


private abbrev edgeCompare : (ℕ × ℕ) → (ℕ × ℕ) → Ordering :=
  compareLex (compareOn Prod.fst) (compareOn Prod.snd)

private instance : Std.LawfulEqCmp edgeCompare where
  compare_self := by intro a; simp [edgeCompare,compareLex,compareOn]
  eq_of_compare := by
    intro a b h
    simp only [edgeCompare,compareLex,compareOn,Ordering.then_eq_eq,Nat.compare_eq_eq] at h
    exact Prod.ext h.1 h.2

private def strictSet (records : List (ℕ × ℕ)) : Std.TreeSet (ℕ × ℕ) edgeCompare :=
  (∅ : Std.TreeSet (ℕ × ℕ) edgeCompare).insertMany (records.filter fun e => e.1 != e.2)

/-- Keep every strict edge exactly once, even if the input repeats records
or includes loops. The dictionary is indexed by whole edge pairs. -/
def strictRecords (records : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (strictSet records).toList

theorem strictRecords_mem (records : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ strictRecords records ↔ e ∈ records ∧ e.1 ≠ e.2 := by
  simp [strictRecords,strictSet,Std.TreeSet.mem_insertMany_list]

theorem strictRecords_nodup (records : List (ℕ × ℕ)) : (strictRecords records).Nodup := by
  change (strictRecords records).Pairwise (fun a b => a ≠ b)
  apply (Std.TreeSet.distinct_toList (t := strictSet records)).imp
  intro a b h heq
  subst b
  exact h Std.ReflCmp.compare_self

theorem strictRecords_length_le (records : List (ℕ × ℕ)) :
    (strictRecords records).length ≤ records.length := by
  have h : (strictRecords records).toFinset ⊆ records.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr ((strictRecords_mem records e).mp (List.mem_toFinset.mp he)).1
  rw [← List.toFinset_card_of_nodup (strictRecords_nodup records)]
  exact (Finset.card_le_card h).trans (List.toFinset_card_le records)

end GreedyShortcuts.ChainCoverFlow.SparseInput
