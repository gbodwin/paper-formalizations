prelude
import Moving
import Init.Data.List.Nat.Pairwise
import Init.Data.List.FinRange
import Init.Data.List.Perm
import Init.Data.AC
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}

abbrev V (b L : Nat) := Sum (Bool × Fin L) (Fin 14 × Fin b)
abbrev E (b L : Nat) := V b L × V b L
def endV (s : Bool) (i : Fin L) : V b L := .inl (s,i)
def node (k : Fin 14) (i : Fin b) : V b L := .inr (k,i)
def pos : V b L → Fin 14
  | .inl (false,_) => 0
  | .inl (true,_) => 13
  | .inr (k,_) => k
def close (x y : V b L) : Prop :=
  (pos x).val ≤ (pos y).val+1 ∧ (pos y).val ≤ (pos x).val+1
def graph (x y : V b L) : Prop := close x y ∧ x≠y
def inner (b L : Nat) : List (V b L) :=
  (List.finRange 14).flatMap fun k => (List.finRange b).map (node k)
def vs (b L : Nat) : List (V b L) :=
  ((List.finRange L).map (endV false) ++ (List.finRange L).map (endV true)) ++ inner b L
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

theorem mapped {X : Type} {n : Nat} {f : Fin n → X} (inj : ∀ x y, f x=f y → x=y) :
    ((List.finRange n).map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne e => ne (inj _ _ e)) (List.nodup_finRange _)

theorem clean : (vs b L).Nodup := by
  have h : (inner b L).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => mapped (by simp [node]),List.Pairwise.imp ?_ (List.nodup_finRange _)⟩
    intro k l ne x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    simp [node,ne] at eq
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨mapped (by simp [endV]),mapped (by simp [endV]),?_⟩,h,?_⟩
  · intro a ha c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    simp [endV]
  · intro a ha c hc
    obtain ⟨k,_,m⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp ha with d|d <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp d <;>
      simp [endV,node]

theorem inside (k : Fin 14) (i : Fin b) : node k i ∈ inner b L :=
  List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

theorem full (x : V b L) : x ∈ vs b L := by
  rcases x with ⟨s,i⟩|⟨k,i⟩
  · apply List.mem_append_left
    cases s
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))
  · exact List.mem_append_right _ (inside k i)

theorem countInner : (inner b L).length=14*b := by
  rw [inner,List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  exact (mconst (List.finRange 14) b).trans (by rw [List.length_finRange])

theorem order : (vs b L).length=L+L+14*b := by
  simp [vs,countInner,Nat.add_assoc]

theorem minimum (x : V b L) :
    ∃ l : List (V b L), l.Nodup ∧ l.length=b ∧ ∀ y ∈ l, graph x y := by
  let k : Fin 14 := if (pos x).val=0 then 1 else ⟨(pos x).val-1,by omega⟩
  refine ⟨(List.finRange b).map (node k),mapped (by simp [node]),by simp,?_⟩
  intro y m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have a : (pos x).val ≤ k.val+1 ∧ k.val ≤ (pos x).val+1 ∧ (pos x).val≠k.val := by
    unfold k;split <;> simp <;> omega
  exact ⟨⟨a.1,a.2.1⟩,fun eq => a.2.2 (congrArg (fun z => (pos z).val) eq)⟩

theorem gap {l : List (E b L)} (t : Trail id x y l)
    (s : ∀ e ∈ l, ValidArc graph e) :
    (pos x).val ≤ (pos y).val+l.length ∧ (pos y).val ≤ (pos x).val+l.length := by
  induction t with
  | stay => simp
  | step a =>
    rcases s a (by simp) with e|e
    · simp [e]
    · exact e.1
  | flip _ ih => exact (ih s).symm
  | join _ _ ih ij =>
    have a := ih (fun e h => s e (List.mem_append_left _ h))
    have c := ij (fun e h => s e (List.mem_append_right _ h))
    rw [List.length_append];omega

theorem dichotomy (u : Near graph (fun _ => 0) 12 (x,y)) :
    close x y ∨ x ∈ inner b L ∨ y ∈ inner b L := by
  obtain ⟨l,t,s,h⟩ := u
  have a := gap t s
  rcases x with ⟨r,i⟩|⟨k,i⟩
  · rcases y with ⟨v,j⟩|⟨k,j⟩
    · left;cases r <;> cases v <;> simp [pos,close] at a ⊢ <;> omega
    · exact .inr (.inr (inside k j))
  · exact .inr (.inl (inside k i))
end Corridor
