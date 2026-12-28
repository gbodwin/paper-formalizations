import ReadDepth

namespace IndependentDepth
open RestorableShortestPaths AppendixTree Comb Lower IndependentObservation
variable {ds : List ℕ}

/-- Any nonempty family of complete branches extends every represented prefix. -/
theorem extend (p : Leaf ds) {w : Node} (hw : w ∈ nodes ds) :
    ∃ q : Leaf ds, w <+: q.word := by
  induction p generalizing w with
  | stop =>
    have : w = [] := by simpa [nodes] using hw
    exact ⟨.stop,by simp [this]⟩
  | @branch d ds i p ih =>
    rw [nodes] at hw
    rcases Finset.mem_union.mp hw with h|h
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨.branch j p,(List.take_prefix _ _).trans (List.prefix_append _ _)⟩
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨q,hq⟩ := ih hu
      exact ⟨.branch j q,(block_prefix j j u q.word).mpr ⟨rfl,hq⟩⟩

theorem represented (p : Leaf ds) (u : Vertex ds) : ∃ q : Leaf ds, u.val.reverse <+: q.word := by
  obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp u.property
  rw [← eq,List.reverse_reverse]
  exact extend p hw

/-- Exactly the vertices with no child, using only adjacency and the root orientation. -/
theorem leaf_iff (p : Leaf ds) (u : Vertex ds) :
    u.val.reverse ∈ terminals ds ↔
      ∀ v : Vertex ds, (finite ds).adj u v → v.val.length ≤ u.val.length := by
  constructor
  · intro hu v _
    obtain ⟨q,hq⟩ := terminal_iff.mp hu
    obtain ⟨r,hr⟩ := represented p v
    have h := hr.length_le
    rw [List.length_reverse,leaf_depth,← leaf_depth q,hq,List.length_reverse] at h
    exact h
  · intro h
    obtain ⟨q,w,hw⟩ := represented p u
    cases w with
    | nil => exact terminal_iff.mpr ⟨q,by simpa using hw.symm⟩
    | cons b w =>
      have next : (b::u.val).reverse <+: q.word := by
        exact ⟨w,by simpa using hw⟩
      let v : Vertex ds := ⟨b::u.val,supported q next⟩
      have bad := h v (Or.inl ⟨b,rfl⟩)
      simp [v] at bad

theorem all_leaves {d : ℕ} (h : Exact (d::ds))
    (s u : Vertex (d::ds)) (hs : s.val = [])
    (leaf : ∀ v : Vertex (d::ds), (finite (d::ds)).adj u v → v.val.length ≤ u.val.length) :
    (∃! q, Walk (finite (d::ds)) s u q ∧ Simple u q) ∧
    distance (finite (d::ds)) s u = some (d::ds).sum ∧
    (d = 1 → distance (finite (d::ds)) s u = some (ds.length+1)) ∧
    (2 ≤ d → ∃ k, distance (finite (d::ds)) s u = some k ∧ k ≤ 2*d) := by
  obtain ⟨p⟩ := exists_leaf h
  exact all_terminals h s u hs ((leaf_iff p u).mpr leaf)

#print axioms leaf_iff
#print axioms all_leaves
end IndependentDepth
