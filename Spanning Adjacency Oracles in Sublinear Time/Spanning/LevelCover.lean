import Spanning.LevelQuery

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

/-- Neighbors in a surviving cluster at the start of a round. -/
def adjacent (t : ℕ) (v c : Vertex n) :=
  (group (start p t) c).filter fun w => key v w ∈ I.graph

def near (t : ℕ) (v : Vertex n) :=
  univ.filter fun c => start p t v ≠ some c ∧ (adjacent p t v c).Nonempty

def charge (v c : Vertex n) : Graph (Vertex n) :=
  match witness p v c with
  | some w => {key v w}
  | none => (adjacent p (stop p v) v c).image (key v)

def attachments (v : Vertex n) :=
  (range p.rounds).image fun t => key v ((pick p t (start p t) v).getD v)

def bill (v : Vertex n) :=
  attachments p v ∪ (near p (stop p v) v).biUnion (charge p v)

theorem belongs {t : ℕ} {v w c : Vertex n} (g : key v w ∈ I.graph)
    (e : start p t w = some c) (d : start p t v ≠ some c) :
    w ∈ adjacent p t v c ∧ c ∈ near p t v := by
  have q : w ∈ adjacent p t v c := mem_filter.mpr ⟨mem_group.mpr e,g⟩
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,d,w,q⟩⟩

theorem billed_record {v w : Vertex n} (h : record p v w) : key v w ∈ bill p v := by
  have g := (saved_sub p) (recorded_key p h)
  rcases h with ⟨t,lt,_,_,q⟩|⟨c,r⟩
  · exact mem_union_left _ (mem_image.mpr ⟨t,mem_range.mpr lt,by rw [q]; rfl⟩)
  · obtain ⟨d,_,e⟩ := witness_ok p r
    exact mem_union_right _ (mem_biUnion.mpr ⟨c,(belongs p g e d).2,by simp [charge,r]⟩)

theorem billed_extra {v w : Vertex n} (g : key v w ∈ I.graph)
    (early : stop p v ≤ stop p w) (yes : side p v w = true) : key v w ∈ bill p v := by
  obtain ⟨c,e⟩ := (stage_iff p).mpr early
  have t : start p (stop p v) v ≠ some c ∧ witness p v c = none := by
    simpa [side,e] using yes
  obtain ⟨a,b⟩ := belongs p g e t.1
  refine mem_union_right _ (mem_biUnion.mpr ⟨c,b,?_⟩)
  rw [charge,t.2]
  exact mem_image_of_mem _ a

theorem billed : (I.graph.filter fun e => lookup p e) ⊆ univ.biUnion (bill p) := by
  intro e he
  obtain ⟨g,u⟩ := mem_filter.mp he
  rw [lookup,Bool.or_eq_true,decide_eq_true_eq] at u
  rcases u with r|r
  · obtain ⟨_,v,w,rfl,h⟩ := mem_filter.mp r
    exact mem_biUnion.mpr ⟨v,mem_univ _,billed_record p h⟩
  · have eq := canonical I.simple g
    have k : key e.1 e.2 ∈ I.graph := by rwa [eq]
    split at r
    next early =>
      exact mem_biUnion.mpr ⟨e.1,mem_univ _,by have h := billed_extra p k early r; rwa [eq] at h⟩
    next later =>
      rw [key_swap] at k
      refine mem_biUnion.mpr ⟨e.2,mem_univ _,?_⟩
      have h := billed_extra p k (Nat.le_of_not_ge later) r
      rwa [key_swap,eq] at h

end Spanning.Levels
