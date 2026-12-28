import Depth
import FinitePath
namespace IndependentDepth
open RestorableShortestPaths AppendixTree Comb Lower IndependentObservation

/-- Read back at the graph's own represented vertices, independent of a
particular choice of leaf name or finite-root witness. -/
theorem all_terminals {d : ℕ} {ds : List ℕ} (h : Exact (d::ds))
    (s u : Vertex (d::ds)) (hs : s.val = []) (hu : u.val.reverse ∈ terminals (d::ds)) :
    (∃! q, Walk (finite (d::ds)) s u q ∧ Simple u q) ∧
    distance (finite (d::ds)) s u = some (d::ds).sum ∧
    (d = 1 → distance (finite (d::ds)) s u = some (ds.length+1)) ∧
    (2 ≤ d → ∃ k, distance (finite (d::ds)) s u = some k ∧ k ≤ 2*d) := by
  obtain ⟨p,hp⟩ := terminal_iff.mp hu
  have er : s = root p := Subtype.ext (hs.trans (root_val p).symm)
  have eu : u = tip p := Subtype.ext (by rw [tip_val,hp,List.reverse_reverse])
  subst s
  subst u
  obtain ⟨_,dist,unit,big⟩ := DepthAudit.observation1a d ds h
  exact ⟨one_route p,actual p,fun eq => (dist p).trans (congrArg some (unit eq)),
    fun ge => ⟨_,dist p,big ge⟩⟩

theorem attained_vertex {d : ℕ} {ds : List ℕ} (h : Exact (d::ds)) :
    ∃ s u : Vertex (d::ds), s.val = [] ∧ u.val.reverse ∈ terminals (d::ds) ∧
      distance (finite (d::ds)) s u = some (d::ds).sum := by
  obtain ⟨p⟩ := exists_leaf h
  exact ⟨root p,tip p,root_val p,terminal_iff.mpr ⟨p,by simp⟩,actual p⟩

theorem unit_chain (f : ℕ) :
    Nonempty (Leaf (widths 1 f)) ∧
      ∀ p : Leaf (widths 1 f), distance (finite (widths 1 f)) (root p) (tip p) = some f :=
  ⟨⟨firstLeaf (t:=1) le_rfl f⟩,fun p => (actual p).trans (congrArg some (DepthAudit.units f))⟩

theorem unit_three :
    Exact [1,1,1] ∧ Nonempty (Leaf [1,1,1]) ∧
    (∀ p : Leaf [1,1,1], distance (finite [1,1,1]) (root p) (tip p) = some 3) ∧
    2*(1:ℕ) < 3 := by
  have h : Exact [1,1,1] := by simp [Exact]
  exact ⟨h,exists_leaf h,fun p => actual p,by decide⟩

theorem domain :
    Exact [2] ∧ Exact [4,2] ∧ Exact [16,4,2] ∧
    ¬ Exact [0] ∧ ¬ Exact [0,0] ∧ ¬ Exact [5,2] ∧ ¬ Exact [2,1,1,1] := by
  simp [Exact]

#print axioms all_terminals
#print axioms attained_vertex
#print axioms unit_chain
#print axioms unit_three
#print axioms domain
end IndependentDepth
