import Spanning.Breadth

namespace Spanning.Breadth
open Finset
variable {n : ℕ} {I : Input n} {x y : Vertex n} {s : Data n} {T : Finset (Vertex n)}

def push (s : Data n) (x y : Vertex n) : Data n :=
  ⟨insert y s.seen,s.queue ++ [y],insert (key x y) s.edges⟩

theorem Valid.push_ok (a : Valid I s T) (p : x ∈ s.queue) (fresh : y ∉ s.seen)
    (g : y ∈ I.neighbors x) : Valid I (push s x y) T := by
  have xs := ((a.waiting x).mp p).1
  have xy : x ≠ y := fun e => fresh (e ▸ xs)
  have miss : y ∉ s.queue := fun h => fresh ((a.waiting y).mp h).1
  have nt : y ∉ T := fun h => fresh (a.done h)
  have sub : s.edges ⊆ (push s x y).edges := subset_insert _ _
  have reach : Reach (push s x y).edges x y := adjacent (mem_insert_self _ _)
  constructor
  · exact Subset.trans a.done (subset_insert _ _)
  · intro v
    simp only [push,List.mem_append,List.mem_singleton,a.waiting,mem_insert]
    by_cases eq : v = y
    · simp [eq,nt]
    · simp [eq]
  · simp [push,List.nodup_append,a.unique]
    rintro _ m rfl
    exact miss m
  · have toX (v : Vertex n) (h : v ∈ (push s x y).queue) : Reach (push s x y).edges v x := by
      simp only [push,List.mem_append,List.mem_singleton] at h
      rcases h with old|rfl
      · exact (a.connected _ old _ p).mono sub
      · exact reach.symm
    exact fun u hu v hv => (toX u hu).trans (toX v hv).symm
  · intro u hu v hv
    obtain ⟨m,r⟩ := a.scanned u hu v hv
    exact ⟨mem_insert_of_mem m,r.mono sub⟩
  · exact insert_subset ((I.exactList x y).mp g) a.sub
  · intro e he
    rcases mem_insert.mp he with rfl|old
    · rcases order_key x y with o|o <;> simp [push,o,xs]
    · exact ⟨mem_insert_of_mem (a.ends _ old).1,mem_insert_of_mem (a.ends _ old).2⟩
  · simp only [push,card_insert_of_notMem fresh]
    have u := card_pos.mpr (show s.seen.Nonempty from ⟨x,xs⟩)
    have h := a.size
    exact (card_insert_le _ _).trans (by omega)
  · refine attach a.forest xy ?_
    intro f hf
    obtain ⟨l,r⟩ := a.ends f hf
    exact ⟨fun e => fresh (e ▸ l),fun e => fresh (e ▸ r)⟩

end Spanning.Breadth
