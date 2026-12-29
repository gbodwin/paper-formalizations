import GreedyShortcuts.ChainCoverSparseInput
import GreedyShortcuts.ChainCoverInputOrder
import GreedyShortcuts.DirectedMap

/-! Prepare actual sparse edge records for the packed split network.
The compact labels omit isolated vertices and follow a computed topological
order. The reverse map preserves the original vertex labels. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking

structure Prepared where
  labels : Array ℕ
  edges : List (Fin labels.size × Fin labels.size)

namespace Prepared

def label (p : Prepared) (i : Fin p.labels.size) : ℕ := p.labels[i.val]

def graph (p : Prepared) (i j : Fin p.labels.size) : Prop := (i,j) ∈ p.edges

structure Matches (p : Prepared) (records : List (ℕ × ℕ)) : Prop where
  injective : Function.Injective p.label
  vertices : ∀ v : ℕ, (∃ i, p.label i = v) ↔
    ∃ e ∈ records, e.1 ≠ e.2 ∧ (v = e.1 ∨ v = e.2)
  edges : ∀ i j, p.graph i j ↔ (p.label i,p.label j) ∈ records ∧ p.label i ≠ p.label j
  nodup : p.edges.Nodup
  forward : ∀ i j, p.graph i j → i < j
  size_le : p.labels.size ≤ 2*(strictRecords records).length

theorem acyclic {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records) :
    Acyclic p.graph := by
  have hle {u v : Fin p.labels.size} {q : DWalk u v}
      (h : Allowed p.graph q) : u ≤ v := by
    induction q with
    | nil => exact le_rfl
    | @cons a b t ha q ih =>
      obtain ⟨he,hq⟩ := (allowed_cons p.graph ha q).mp h
      exact (hp.forward a b he).le.trans (ih hq)
  apply (acyclic_iff_reachable_antisymm _).mpr
  rintro a b ⟨q,hq⟩ ⟨r,hr⟩
  exact le_antisymm (hle hq) (hle hr)

end Prepared

private def arrange (edges : List (ℕ × ℕ)) (base : LabelTable)
    (order : List (Fin base.vertices.size)) : Prepared :=
  let table := LabelTable.ofLabels (order.map base.label)
  ⟨table.vertices,table.boundedEdges edges⟩

/-- Compute compact, topologically ordered input from arbitrary numeric
edge records. Cyclic strict inputs have no complete order. -/
def prepare (records : List (ℕ × ℕ)) : Option Prepared :=
  let clean := strictRecords records
  let base := LabelTable.ofEdges clean
  (Topological.order (base.boundedEdges clean)).map (arrange clean base)

private theorem arrange_matches (records : List (ℕ × ℕ))
    (order : List (Fin (LabelTable.ofEdges (strictRecords records)).vertices.size))
    (ho : Topological.order ((LabelTable.ofEdges (strictRecords records)).boundedEdges
      (strictRecords records)) = some order) :
    (arrange (strictRecords records) (LabelTable.ofEdges (strictRecords records)) order).Matches
      records := by
  let clean := strictRecords records
  let base := LabelTable.ofEdges clean
  let labels := order.map base.label
  let table := LabelTable.ofLabels labels
  obtain ⟨hn,hm,horder⟩ := Topological.order_sound ho
  have hbase := LabelTable.ofEdges_consistent clean
  have htable := LabelTable.ofLabels_consistent labels
  have hlabels : table.vertices.toList = labels :=
    LabelTable.ofLabels_vertices (hn.map (LabelTable.label_injective hbase))
  have hlength : order.length = base.vertices.size := by
    have h : order.toFinset = Finset.univ := by
      ext i
      simp [hm i]
    rw [← List.toFinset_card_of_nodup hn,h,Finset.card_univ,Fintype.card_fin]
  have hnsize : table.vertices.size = base.vertices.size := by
    rw [Array.size_eq_length_toList,hlabels,List.length_map,hlength]
  have hpair : table.vertices.toList.Pairwise (fun a b => (b,a) ∉ clean) := by
    rw [hlabels]
    exact List.pairwise_map.mpr (horder.imp (fun {i j} he hab =>
      he ((LabelTable.boundedEdges_iff hbase clean j i).mpr hab)))
  change (Prepared.mk table.vertices (table.boundedEdges clean)).Matches records
  refine ⟨LabelTable.label_injective htable,?_,?_,
    LabelTable.boundedEdges_nodup htable (strictRecords_nodup records),?_,?_⟩
  · intro v
    change (∃ i, table.label i = v) ↔ _
    rw [LabelTable.label_range_iff,← Array.mem_toList_iff,hlabels,List.mem_map]
    have he : (∃ i, i ∈ order ∧ base.label i = v) ↔ v ∈ base.vertices := by
      simpa only [hm,true_and] using LabelTable.label_range_iff base v
    rw [he,LabelTable.ofEdges_vertex_iff]
    simp only [clean,strictRecords_mem]
    constructor
    · rintro ⟨e,⟨hr,hn⟩,hv⟩
      exact ⟨e,hr,hn,hv⟩
    · rintro ⟨e,hr,hn,hv⟩
      exact ⟨e,⟨hr,hn⟩,hv⟩
  · intro i j
    change (i,j) ∈ table.boundedEdges clean ↔ _
    rw [LabelTable.boundedEdges_iff htable]
    apply strictRecords_mem
  · intro i j h
    change (i,j) ∈ table.boundedEdges clean at h
    have he := (LabelTable.boundedEdges_iff htable clean i j).mp h
    have hne : i ≠ j := by
      intro hij
      subst j
      exact ((strictRecords_mem records _).mp he).2 rfl
    by_contra hlt
    have hji : j.val < i.val := by
      have hh : ¬i.val < j.val := hlt
      have hh' : i.val ≠ j.val := fun he => hne (Fin.ext he)
      omega
    have hi : i.val < table.vertices.toList.length := i.isLt
    have hj : j.val < table.vertices.toList.length := j.isLt
    have hb := List.pairwise_iff_getElem.mp hpair j.val i.val hj hi hji
    exact hb (by simpa [LabelTable.label] using he)
  · change table.vertices.size ≤ 2*clean.length
    rw [hnsize]
    exact LabelTable.ofEdges_size_le clean

/-- Every successful preparation represents exactly the strict support of
the input, with an injective inverse and all output edges forward. -/
theorem prepare_sound {records : List (ℕ × ℕ)} {out : Prepared}
    (h : prepare records = some out) : out.Matches records := by
  let clean := strictRecords records
  let base := LabelTable.ofEdges clean
  change (Topological.order (base.boundedEdges clean)).map (arrange clean base) = some out at h
  cases hs : Topological.order (base.boundedEdges clean) with
  | none => simp [hs] at h
  | some xs =>
    have he : arrange clean base xs = out := by simpa [hs] using h
    rw [← he]
    exact arrange_matches records xs hs

/-- If the strict input has no cycles on its declared ambient vertex
range, the worklist succeeds. Isolated ambient labels need not be listed. -/
theorem prepare_complete (records : List (ℕ × ℕ)) (total : ℕ)
    (bound : ∀ u v, (u,v) ∈ records → u < total ∧ v < total)
    (dag : Acyclic (fun u v : Fin total => (u.val,v.val) ∈ records)) :
    ∃ out, prepare records = some out := by
  let clean := strictRecords records
  let base := LabelTable.ofEdges clean
  let edges := base.boundedEdges clean
  have hconsistent := LabelTable.ofEdges_consistent clean
  have hrange (i : Fin base.vertices.size) : base.label i < total := by
    have hv : base.label i ∈ base.vertices := (LabelTable.label_range_iff base _).mp ⟨i,rfl⟩
    obtain ⟨⟨a,b⟩,he,hv⟩ := (LabelTable.ofEdges_vertex_iff clean _).mp hv
    have hb := bound a b ((strictRecords_mem records _).mp he).1
    rcases hv with h | h
    · simpa [h] using hb.1
    · simpa [h] using hb.2
  let embed (i : Fin base.vertices.size) : Fin total := ⟨base.label i,hrange i⟩
  have hi : Function.Injective embed := by
    intro a b he
    exact LabelTable.label_injective hconsistent (congrArg Fin.val he)
  have hmap (i j : Fin base.vertices.size) (he : (i,j) ∈ edges) :
      ((embed i).val,(embed j).val) ∈ records :=
    ((strictRecords_mem records _).mp ((LabelTable.boundedEdges_iff hconsistent clean i j).mp he)).1
  have hdag : Acyclic (fun i j => (i,j) ∈ edges) := by
    intro u p hp
    let f := DirectedMap.hom embed hi
    have h := dag (embed u) (p.map f) (DirectedMap.allowed_map embed hi hmap p hp)
    exact (Walk.length_map f p).symm.trans h
  have hstrict (i : Fin base.vertices.size) : (i,i) ∉ edges := fun h =>
    ((strictRecords_mem records _).mp ((LabelTable.boundedEdges_iff hconsistent clean i i).mp h)).2 rfl
  obtain ⟨xs,hxs⟩ := Topological.order_complete edges hdag hstrict
  refine ⟨arrange clean base xs,?_⟩
  change (Topological.order edges).map (arrange clean base) = some _
  rw [hxs]
  rfl

end GreedyShortcuts.ChainCoverFlow.SparseInput
