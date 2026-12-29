import Spanning.MatchTable

namespace Spanning.Lower.Matching
open Finset
variable {n s : ℕ} {V : Type} [Fintype V]
    (rank : PortPair V s ↪ ℕ) (L : Bundle V s ≃ Vertex n) (M N : Matching V s)

noncomputable def expanded : Input n := (M.packed rank).input L

def row (v : V) := fun i : Fin s × Fin s => M.mate (v,i)

theorem row_sub {u v : Vertex n}
    (same : M.row (L.symm u).1 = N.row (L.symm u).1)
    (h : key u v ∈ (M.expanded rank L).graph) : key u v ∈ (N.expanded rank L).graph := by
  rcases mem_union.mp h with wires|spokes
  · apply mem_union_left
    obtain ⟨e,_,q⟩ := mem_image.mp wires
    have first : (L.symm u).1 = e.val.1 ∨ (L.symm u).1 = (M.mate e.val).1 := by
      rcases Frame.key_cases q with a|a
      · left
        rw [← a.1,Equiv.symm_apply_apply]
        rfl
      · right
        rw [← a.2,Equiv.symm_apply_apply]
        rfl
    have existsRead : ∃ i, M.read rank L ((L.symm u).1,i) = key u v := by
      rcases first with a|a
      · refine ⟨e.val.2,?_⟩
        rw [a,read,Prod.eta,M.select_rep]
        exact q
      · refine ⟨(M.mate e.val).2,?_⟩
        rw [a,read,Prod.eta,M.select_mate,M.select_rep]
        exact q
    obtain ⟨i,z⟩ := existsRead
    rw [M.read_same rank L N _ (congrFun same i)] at z
    exact mem_image.mpr ⟨_,mem_univ _,z⟩
  · exact mem_union_right _ spokes

theorem row_adj {u : Vertex n} (same : M.row (L.symm u).1 = N.row (L.symm u).1)
    (v : Vertex n) :
    key u v ∈ (M.expanded rank L).graph ↔ key u v ∈ (N.expanded rank L).graph :=
  ⟨M.row_sub rank L N same,N.row_sub rank L M same.symm⟩

theorem row_list {u : Vertex n} (same : M.row (L.symm u).1 = N.row (L.symm u).1) :
    (M.expanded rank L).neighbors u = (N.expanded rank L).neighbors u := by
  change raw (M.expanded rank L).graph u = raw (N.expanded rank L).graph u
  unfold raw
  congr 1
  ext v
  simp only [mem_filter,M.row_adj rank L N same v]

def atVertex : Probe n → Vertex n
| .degree u | .matrix u _ | .entry u _ => u

theorem one_row (q : Probe n)
    (same : M.row (L.symm (atVertex q)).1 = N.row (L.symm (atVertex q)).1) :
    (M.expanded rank L).reply q = (N.expanded rank L).reply q := by
  cases q with
  | degree u =>
    simp only [Input.reply,Input.degree,M.row_list rank L N (u := u) same]
  | entry u j =>
    simp only [Input.reply,Input.entry,M.row_list rank L N (u := u) same]
  | matrix u v =>
    simp only [Input.reply,Input.adj,M.row_adj rank L N (u := u) same v]

end Spanning.Lower.Matching
