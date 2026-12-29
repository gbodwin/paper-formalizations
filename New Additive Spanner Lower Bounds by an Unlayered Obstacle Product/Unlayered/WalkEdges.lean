import Unlayered.GridEdges
namespace Unlayered.Grid
open SimpleGraph Finset
noncomputable section
open scoped Classical

variable {w h r : ℕ} {W : Finset Vec} (hg : Conditions w h r W)

theorem step_adj (a : Index w h r W) {i : ℕ} (hi : i < len hg a) :
    (graph w h r W).Adj (point hg a i) (point hg a (i+1)) := by
  have he : edge hg a i ∈ edges (graph w h r W) := by
    rw [partition hg]
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩
  rw [edges,mem_edgeFinset,edge,mem_edgeSet] at he
  exact he

theorem prefix_walk (a : Index w h r W) {i : ℕ} (hi : i ≤ len hg a) {u : Cell w h}
    (hu : OnRay a.1.val a.2.val i u) :
    ∃ p : (graph w h r W).Walk a.1.val u,
      p.length = i ∧ p.edges.toFinset = (range i).image (edge hg a) := by
  induction i generalizing u with
  | zero =>
    have he : u = a.1.val := ext _ _ (by simpa using hu.1) (by simpa using hu.2)
    subst u
    exact ⟨.nil,rfl,by simp⟩
  | succ i ih =>
    have he : u = point hg a (i+1) :=
      ext _ _ (hu.1.trans (coords hg a hi).1.symm) (hu.2.trans (coords hg a hi).2.symm)
    subst u
    have hj : i < len hg a := hi
    obtain ⟨p,hp,hpe⟩ := ih hj.le (coords hg a hj.le)
    let e := step_adj hg a hj
    refine ⟨p.append e.toWalk,by simp [hp],?_⟩
    have hr : range (i+1) = insert i (range i) := by
      ext x
      simp only [mem_range,mem_insert]
      omega
    rw [Walk.edges_append,List.toFinset_append,hpe,hr,image_insert]
    have he' : e.toWalk.edges.toFinset = {edge hg a i} := by
      simp [Adj.toWalk,edge]
    rw [he']
    ext z
    simp

def walk (a : Index w h r W) : (graph w h r W).Walk a.1.val (target hg a) :=
  (spec hg a).choose

theorem walk_edge_set (a : Index w h r W) :
    (walk hg a).edges.toFinset = pathEdges hg a := by
  have h := (spec hg a).choose_spec
  obtain ⟨q,hq,he⟩ := prefix_walk hg a le_rfl h.1
  rw [h.2.2.2.2.2.2.2 q hq.le] at he
  exact he

theorem exact_partition :
    edges (graph w h r W) = univ.biUnion (fun a => (walk hg a).edges.toFinset) := by
  simp_rw [walk_edge_set]
  exact partition hg

theorem walk_card (a : Index w h r W) :
    (walk hg a).edges.toFinset.card = (walk hg a).length := by
  rw [walk_edge_set,path_card]
  exact (spec hg a).choose_spec.2.1.symm

end
end Unlayered.Grid
