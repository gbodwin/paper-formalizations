import OriginBudget
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

theorem exactSources (nd : s.Nodup) (u : First E s xs) (l : ps.Nodup)
    (row : ∀ z ∈ s, z.1∈ps) (pos : ∀ q∈ps, 0 < mass s Prod.fst q) :
    (select s (fun z => z.2∈xs)).length = ps.length := by
  let a := select s (fun z => z.2∈xs)
  have map : (a.map Prod.fst).Nodup := by
    apply mapDistinct (sub.nodup nd)
    intro x m y j e
    obtain ⟨v,_,_,_,unique⟩ := u y (sel.mp j).1
    exact (unique x (sel.mp m).1 e (sel.mp m).2).trans
      (unique y (sel.mp j).1 rfl (sel.mp j).2).symm
  have onto : ps ⊆ a.map Prod.fst := by
    intro q m
    have h : 0 < (select s (fun y => y.1=q)).length := pos q m
    obtain ⟨z,i⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h)
    obtain ⟨x,n,k,c,_⟩ := u z (sel.mp i).1
    exact List.mem_map.mpr ⟨x,sel.mpr ⟨n,k⟩,c.1.trans (sel.mp i).2⟩
  have fit : a.map Prod.fst ⊆ ps := by
    intro q i
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp i
    exact row z (sel.mp m).1
  have eqn := Nat.le_antisymm (map.length_le_of_subset fit) (l.length_le_of_subset onto)
  rwa [List.length_map] at eqn

theorem sourceSize (nd : s.Nodup) (u : First E s xs) (nx : xs.Nodup)
    (subx : xs ⊆ vs) (pt : 0<T)
    (r : Uniform s Prod.fst ps p T h) (c : Uniform s Prod.snd vs n T D) :
    p ≤ 1048576*(xs.length*D) ∧ xs.length*D ≤ 1048576*p ∧
    p*vs.length ≤ 1099511627776*(xs.length*s.length) ∧
    xs.length*s.length ≤ 1048576*(p*vs.length) := by
  have ph : 0<h := by
    have := r.scale.1
    by_cases hz : h=0
    · rw [hz,Nat.mul_zero] at this;omega
    omega
  let a := select s (fun z => z.2∈xs)
  have eqn : a.length=ps.length := exactSources nd u r.nd r.cover
    (fun q m => by have := (r.bound q m).1; omega)
  have sameMass : ∀ v∈xs, mass a Prod.snd v=mass s Prod.snd v := by
    intro v m
    apply Nat.le_antisymm (mono sub)
    apply (sub.nodup nd).length_le_of_subset
    intro z i
    have e := (sel.mp i).2
    exact sel.mpr ⟨sel.mpr ⟨(sel.mp i).1,e.symm ▸ m⟩,e⟩
  have up := capacity a Prod.snd xs D (fun z m => (sel.mp m).2)
    (fun v m => by rw [sameMass v m];exact (c.bound v (subx m)).2)
  have lo := minimum a Prod.snd xs ((D+1048575)/1048576) nx
    (fun v m => by rw [sameMass v m];have := (c.bound v (subx m)).1;omega)
  rw [eqn] at up lo
  have i := Nat.mul_le_mul_left xs.length
    (show D ≤ 1048576*((D+1048575)/1048576) by omega)
  rw [Nat.mul_left_comm _ 1048576] at i
  have low := r.size.2
  have high := r.size.1
  have a₁ : p ≤ 1048576*(xs.length*D) := by omega
  have a₂ : xs.length*D ≤ 1048576*p := by omega
  refine ⟨a₁,a₂,?_,?_⟩
  · have e := Nat.mul_le_mul_right vs.length low
    rw [Nat.mul_assoc] at e
    have j := Nat.mul_le_mul_right vs.length up
    rw [Nat.mul_right_comm xs.length] at j
    rw [Nat.mul_assoc] at j
    have a := minimum s Prod.snd vs ((D+1048575)/1048576) c.nd
      (fun v m => by have := (c.bound v m).1;omega)
    have b := Nat.mul_le_mul_left vs.length
      (show D ≤ 1048576*((D+1048575)/1048576) by omega)
    rw [Nat.mul_left_comm _ 1048576] at b
    have q := Nat.mul_le_mul_left xs.length (show vs.length*D ≤ 1048576*s.length by omega)
    rw [Nat.mul_left_comm _ 1048576] at q
    omega
  have e := Nat.mul_le_mul_left xs.length (capacity s Prod.snd vs D c.cover
    (fun v m => (c.bound v m).2))
  rw [←Nat.mul_assoc,Nat.mul_right_comm xs.length] at e
  have k := Nat.mul_le_mul_right vs.length a₂
  rw [Nat.mul_assoc 1048576] at k
  omega
end Bridge.Clean.Origin
