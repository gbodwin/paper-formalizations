prelude
import Assembly27
import Scale28
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

def key (x : V b L) := (vs b L).idxOf x

theorem keyInj (e : key x=key y) : x=y := by
  have m := List.idxOf_lt_length_of_mem (full x)
  have n := List.idxOf_lt_length_of_mem (full y)
  have z (i j : Nat) (a : i<(vs b L).length) (c : j<(vs b L).length) (k : i=j) :
      (vs b L)[i]=(vs b L)[j] := by subst j;rfl
  exact (List.getElem_idxOf m).symm.trans ((z _ _ m n e).trans (List.getElem_idxOf n))

instance gd (x y : V b L) : Decidable (graph x y) := by unfold graph close;infer_instance
def edges (b L : Nat) :=
  (pairs (vs b L) (vs b L)).filter (fun e => decide (graph e.1 e.2 ∧ key e.1<key e.2))

theorem simple : (edges b L).Nodup := by
  have m : (pairs (vs b L) (vs b L)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun n e => n (congrArg Prod.snd e)) clean
    · apply List.Pairwise.imp _ clean
      intro a z ne x hx y hy eq
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst eq)
  exact m.filter _

theorem rep : Coordinate.Adj (edges b L) = @graph b L := by
  funext x y
  apply propext
  constructor
  · rintro (m|m)
    · exact (of_decide_eq_true (List.mem_filter.mp m).2).1
    · have z := (of_decide_eq_true (List.mem_filter.mp m).2).1
      exact ⟨z.1.symm,Ne.symm z.2⟩
  · intro c
    rcases Nat.lt_or_gt_of_ne (show key x ≠ key y from fun u => c.2 (keyInj u)) with u|u
    · exact .inl (List.mem_filter.mpr ⟨edge (full _) (full _),decide_eq_true ⟨c,u⟩⟩)
    · exact .inr (List.mem_filter.mpr ⟨edge (full _) (full _),
        decide_eq_true ⟨⟨c.1.symm,Ne.symm c.2⟩,u⟩⟩)

theorem link (c : close x y) : AtMost id (edges b L) 1 (x,y) := by
  by_cases e : x=y
  · subst y;exact Host.stay _ _ _ _
  have m : Coordinate.Adj (edges b L) x y := by rw [rep];exact ⟨c,e⟩
  rcases m with m|m
  · exact ⟨[(x,y)],.step _,Nat.le_refl _,by simpa⟩
  · exact ⟨[(y,x)],.flip (.step (y,x)),Nat.le_refl _,by simpa⟩

def cluster (b L : Nat) (i : Fin 14) :=
  (vs b L).filter fun x => decide ((pos x).val ≤ i.val+1 ∧ i.val ≤ (pos x).val+1)

theorem member {i : Fin 14} : x ∈ cluster b L i ↔
    (pos x).val ≤ i.val+1 ∧ i.val ≤ (pos x).val+1 := by
  simp [cluster,full]

theorem padded (x : V b L) (m : AtMost id (edges b L) 1 (x,y)) :
    y ∈ cluster b L (pos x) := by
  obtain ⟨l,t,u,v⟩ := m
  have z := gap t (by
    intro a h;right
    rw [←rep];exact .inl (v a h))
  simp only at z;rw [member];omega

theorem geometry (p : 0<b) : Bounds.Neighborhood id (edges b L) (List.finRange 14)
    (cluster b L) 14 12 := by
  refine ⟨List.nodup_finRange _,fun _ => clean.filter _,?_,?_,?_,?_⟩
  · intro i
    apply List.length_pos_of_mem (a:=node i ⟨0,p⟩)
    rw [member];simp [pos,node]
  · intro e h
    exact ⟨pos e.1,List.mem_finRange _,padded _ (Host.stay _ _ _ _),
      padded _ ⟨[e],.step _,Nat.le_refl _,by simpa⟩⟩
  · intro x
    exact Nat.le_trans (mono (z:=fun _ => 1) (fun _ _ => by split <;> decide))
      (by simp [mconst])
  · intro i _ u a v c
    let z := @node b L i ⟨0,p⟩
    have hz : close u z := member.mp a
    have hy : close v z := member.mp c
    exact Host.chain (link hz) (Host.rev (link hy)) (by decide)
end Corridor
