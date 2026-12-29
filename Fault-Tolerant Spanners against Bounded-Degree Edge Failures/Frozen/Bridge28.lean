prelude
import Short28
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

def side (x : V b L) := decide (7 ≤ (pos x).val)
def bank (k : Fin 14) (b L : Nat) := (List.finRange b).map (@node b L k)
def pairs (X Y : List (V b L)) := X.flatMap fun x => Y.map (fun y => (x,y))
def crossing (b L : Nat) := pairs (bank 6 b L) (bank 7 b L)
def apart (b L : Nat) :=
  ((pairs (vs b L) (vs b L)).filter fun e => decide (side e.1=side e.2)) ++ crossing b L
def cut (H : Nat) (e : E b L) := if side e.1=side e.2 then 0 else H

theorem card : (crossing b L).length=b*b := by
  rw [crossing,pairs,List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_const',List.sum_replicate_nat]
  simp [bank]

theorem edge {X Y : List (V b L)} (u : x ∈ X) (v : y ∈ Y) :
    (x,y) ∈ pairs X Y :=
  List.mem_flatMap.mpr ⟨x,u,List.mem_map.mpr ⟨y,v,rfl⟩⟩

theorem atBank {i : Fin 14} (lo : 0<i.val) (hi : i.val<13) (m : pos x=i) :
    x ∈ bank i b L := by
  rcases x with ⟨r,j⟩|⟨k,j⟩
  · cases r <;> simp [pos] at m <;> subst i <;> first | exact False.elim (Nat.lt_irrefl _ lo) | exact False.elim (Nat.lt_irrefl _ hi)
  · change k=i at m;subst k
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩

theorem across (c : close x y) (u : side x=false) (v : side y=true) :
    (x,y) ∈ crossing b L := by
  simp [side] at u v
  unfold close at c
  apply edge
  · apply atBank (by decide) (by decide)
    apply Fin.ext;change (pos x).val=6;omega
  · apply atBank (by decide) (by decide)
    apply Fin.ext;change (pos y).val=7;omega

theorem cover : Covers (@graph b L) (apart b L) := by
  intro x y a
  by_cases t : side x=side y
  · exact .inl (List.mem_append_left _ (List.mem_filter.mpr ⟨edge (full x) (full y),
      decide_eq_true t⟩))
  cases u : side x <;> cases v : side y
  · exact False.elim (t (u.trans v.symm))
  · exact .inl (List.mem_append_right _ (across a.1 u v))
  · exact .inr (List.mem_append_right _ (across a.1.symm v u))
  · exact False.elim (t (u.trans v.symm))

theorem legal : Cut (@graph b L) H (cut H) :=
  ⟨by intro x y;simp [cut,eq_comm],by intro x;simp [cut],by
    intro x y _;unfold cut;split <;> omega⟩

theorem cutCost : mass (apart b L) (cut H) ≤ b*b*H := by
  rw [apart,appMass]
  have z {X : List (E b L)} (v : ∀ e ∈ X, side e.1=side e.2) : mass X (cut H)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (mono (z:=fun _ => 0) (fun e m => by simp [cut,v e m]))
    simp [mconst]
  rw [z (fun e m => of_decide_eq_true (List.mem_filter.mp m).2),Nat.zero_add]
  apply Nat.le_trans (mono (z:=fun _ => H) (fun e _ => by unfold cut;split <;> omega))
  rw [mconst,card];exact Nat.le_refl _

def job (i : Fin L) : E b L := (endV false i,endV true i)
def demand (b L : Nat) := (List.finRange L).map (@job b L)

theorem unit (p : 0<W) :
    WeightedUnit (fun _ => W) (demand b L) := by
  intro r v
  let f := fun i : Fin L => if r then (@job b L i).2 else (@job b L i).1
  have nd : ((List.finRange L).map f).Nodup := by
    apply mapped
    cases r <;> simp [f,job,endV]
  rw [demand,mapMass]
  have z := oneHit nd v
  rw [mapMass] at z
  exact Nat.le_trans z p

theorem near (p : 0<b) : Local (@graph b L) 160 (demand b L) := by
  intro e _
  have z : Cut (@graph b L) 0 (fun _ => 0) := ⟨by simp,by simp,by simp⟩
  obtain ⟨l,t,v,n,_⟩ := onward (r:=12) (x:=e.1) (y:=e.2) p cover z (by omega)
  exact ⟨l,t,v,by rw [mconst,Nat.mul_zero];omega⟩

theorem separated (i : Fin L) : sep graph (cut H) H (@job b L i)=1 := by
  unfold sep
  split
  next m =>
    obtain ⟨l,t,_,d⟩ := m
    obtain ⟨e,u,z⟩ := crosses_trail (side:=side) t (by
      change side (@endV b L false i) ≠ side (endV true i)
      simp [side,pos,endV];exact decide_eq_true (by decide : 7≤13))
    have k := summand u (cut H)
    rw [show cut H e=H by exact ite_eq_right z] at k
    have := List.length_pos_of_mem u
    omega
  next => rfl

theorem necessary {s : Nat} (p : 0<b) (u : 0<W) (v : 0<s)
    (ex : Expansion (@graph b L) (WeightedUnit (fun _ => W)) 160 s 1 B) :
    L ≤ b*b*B := by
  have e := ex _ (unit u) (near p) _ cover _ legal
  rw [demand,mapMass,Nat.mul_one] at e
  simp only [separated,mconst,List.length_finRange,Nat.mul_one] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos v (by decide : 0<160))
  rw [Nat.mul_right_comm (b*b)]
  exact Nat.le_trans e (Nat.mul_le_mul_right _ cutCost)
end Corridor
