prelude
import Witness48
namespace Gap48
open JointCover Corridor
variable {b L : Nat}
def len (b L : Nat) (i : Fin 14) := (cluster b L i).length
def vertex (b L : Nat) (i : Fin 14) := (cluster b L i).get
def region (b L : Nat) (i : Fin 14) (z : V b L) := decide (z ∈ cluster b L i)
abbrev js := List.finRange 14

theorem lengths (i : Fin 14) : b ≤ len b L i ∧ len b L i ≤ (vs b L).length := by
  have nd : (bank i b L).Nodup := mapped (by simp [node])
  have sub : bank i b L ⊆ cluster b L i := by
    intro v m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    rw [member];simp [node,pos]
  exact ⟨by simpa only [len,bank,List.length_map,List.length_finRange] using nd.length_le_of_subset sub,
    List.length_filter_le ..⟩

theorem unique (p : 0<b) (i : Fin 14) (u v : Fin (len b L i))
    (e : vertex b L i u = vertex b L i v) : u=v :=
  Fin.ext (((geometry (L:=L) p).nodes i).getElem_inj.mp e)

theorem localGeometry (p : 0<b) :
    ClusterLaw.Geometry (n:=len b L) id (edges b L) js (vertex b L) (region b L) 14 12 1 := by
  have g := geometry (L:=L) p
  refine ⟨g.unique,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,a,u,v⟩ := g.coverage _ he
    exact ⟨i,a,by simp only [JointCover.inside,decide_eq_true_eq,Bool.and_eq_true,region,u,v,and_self]⟩
  · intro z;simpa [present,region] using g.count z
  · intro i m u v
    exact g.short i m _ (List.get_mem _ u) _ (List.get_mem _ v)
  · intro i _
    refine ⟨fun z => if e : z ∈ cluster b L i then
      ⟨_,List.idxOf_lt_length_of_mem e⟩ else ⟨0,g.nonempty i⟩,?_⟩
    intro z h
    have m := of_decide_eq_true h
    simp only [m,↓reduceDIte]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
  · intro i _ z
    rw [show mass (LocalGraph.vs (len b L i)) (fun x => hit z (vertex b L i x)) =
      mass (cluster b L i) (hit z) from WalkMix.enumerate _ _]
    by_cases h : z ∈ cluster b L i
    · simpa [region,present,h] using Fabric.oneHit (g.nodes i) z
    · apply Nat.le_trans (mono (z:=fun _=>0) ?_)
      · simp [mconst]
      · intro x hx
        have n : z ≠ x := by intro e;exact h (e.symm ▸ hx)
        simp [hit,Ne.symm n]
end Gap48
