prelude
import Cover28
import Scale47
namespace Relay
open JointCover Host Corridor
variable {b L W R c d : Nat}
theorem levels {x y : V b L} {n : Nat} (a : AtMost id (edges b L) n (x,y)) :
    (pos x).val ≤ (pos y).val+n ∧ (pos y).val ≤ (pos x).val+n := by
  obtain ⟨l,t,u,v⟩ := a
  have z := gap t (by
    intro e h;right
    rw [←rep];exact .inl (v e h))
  simp only at z;omega

theorem climbCorridor {x y : V b L} {n : Nat} (p : 0<b)
    (z : (pos x).val ≤ (pos y).val+n+1 ∧ (pos y).val ≤ (pos x).val+n+1) :
    AtMost id (edges b L) (n+1) (x,y) := by
  induction n generalizing x with
  | zero => exact link (by unfold close;omega)
  | succ n ih =>
    let i : Fin 14 := if _ : (pos x).val < (pos y).val then ⟨(pos x).val+1,by omega⟩
      else ⟨(pos x).val-1,by omega⟩
    let v := @node b L i ⟨0,p⟩
    have m : pos v=i := rfl
    have e : close x v := by unfold close;rw [m];unfold i;split <;> simp <;> omega
    exact chain (link e) (ih (x:=v) (by rw [m];unfold i;split <;> simp <;> omega)) (by omega)

theorem distinct : (demand b L).Nodup := mapped (by simp [job,endV])

theorem light (v : V b L) : load id (demand b L) v ≤ 1 := by
  rcases v with ⟨s,i⟩|⟨j,i⟩
  · apply Nat.le_trans _ (unit (W:=1) (b:=b) (L:=L) (by decide) s (.inl (s,i)))
    apply mono
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    cases s <;> simp [incident,Moving.loadSide,hit,job,endV]
  · unfold load demand
    rw [Fabric.mapMass];simp [incident,job,endV,mconst]

def orient (e : E b L) := if side e.1 then e.swap else e
def middle (b L : Nat) := (edges b L).filter (fun e => decide (side e.1 ≠ side e.2))

theorem middleSize : (middle b L).length ≤ b*b := by
  have strict {e : E b L} (m : e ∈ middle b L) : key e.1 < key e.2 :=
    (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp m).1).2).2
  have nd : ((middle b L).map orient).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (middle b L).Nodup from simple.filter _)
    rintro ⟨x,y⟩ ⟨u,v⟩ a z ne e
    have h := strict a
    have k := strict z
    simp only at h k
    simp only [orient,Prod.swap_prod_mk] at e
    split at e <;> split at e <;> simp at e <;> obtain ⟨rfl,rfl⟩ := e <;>
      first | exact ne rfl | omega
  have s : (middle b L).map orient ⊆ crossing b L := by
    intro e m
    obtain ⟨⟨u,v⟩,z,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,g⟩ := List.mem_filter.mp z
    have y := of_decide_eq_true g
    have h := (of_decide_eq_true (List.mem_filter.mp a).2).1.1
    change side u ≠ side v at y
    change close u v at h
    cases i : side u <;> cases j : side v
    · exact False.elim (y (i.trans j.symm))
    · simpa [orient,i] using across h i j
    · simpa [orient,i] using across h.symm j i
    · exact False.elim (y (i.trans j.symm))
  simpa only [List.length_map,card] using nd.length_le_of_subset s

theorem physical {p : Plan (E b L) (E b L)}
    (hp : Routes id id (demand b L) (edges b L) d R c p) : L*d ≤ b*b*c := by
  have cross (e) (m : e ∈ demand b L) : crosses side e := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    simp [job,side,crosses,endV,pos];exact decide_eq_true (by decide : 7≤13)
  have e := cut_bound (cut:=middle b L) hp distinct cross
    (fun _ m h => List.mem_filter.mpr ⟨m,decide_eq_true (show side _ ≠ side _ from h)⟩)
  rw [demand,List.length_map,List.length_finRange] at e
  exact Nat.le_trans e (Nat.mul_le_mul_right _ middleSize)

end Relay
