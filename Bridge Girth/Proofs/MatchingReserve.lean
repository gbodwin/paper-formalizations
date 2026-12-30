import MatchingRows
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}
open Offline Three Forest Forest.Vertex
abbrev Pad := List (Nat × Nat)
abbrev Node6 := Vertex ⊕ Nat
variable {s : List Row} {D : Pad} {N b : Nat} {u v : List Nat}

def spare (x : Nat × Nat) : Node6 × Node6 := (.inr x.1,.inr x.2)
def original (c : Nat) : Node6 × Node6 := (.inl (src c),.inl (dst c))
def demands (N : Nat) (D : Pad) := (List.range N).map original ++ D.map spare

theorem padding (pay : N≤p) (fit : p≤(n/4)^2) :
    ∃ D : Pad, Strong.H30.Simple (2*(n/4)) D ∧
      (demands N D).Nodup ∧ (demands N D).length=p := by
  obtain ⟨j,_,z⟩ := Strong.H30.many (n/4)
  let D := (Strong.H30.bipartite (n/4)).take (p-N)
  have a := List.take_sublist (p-N) (Strong.H30.bipartite (n/4))
  refine ⟨D,⟨a.nodup j.1,fun _ i => j.2 _ (a.subset i)⟩,List.nodup_append.mpr
    ⟨mapDistinct List.nodup_range ?_,mapDistinct (a.nodup j.1) ?_,?_⟩,?_⟩
  · intro i _ k _ e; exact src.inj (Sum.inl.inj (Prod.mk.inj e).1)
  · intro i _ k _ e; exact Prod.ext (Sum.inr.inj (Prod.mk.inj e).1)
      (Sum.inr.inj (Prod.mk.inj e).2)
  · intro x i y k e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    simp [original,spare] at e
  rw [Nat.pow_two] at fit
  simp only [demands,D,List.length_append,List.length_map,List.length_range,List.length_take,z]
  omega

inductive extendGraph (G : Vertex → Vertex → Prop) (D : Pad) : Node6 → Node6 → Prop
| old {x y : Vertex} : G x y → extendGraph G D (.inl x) (.inl y)
| new {x y : Nat} : (x,y)∈D → extendGraph G D (.inr x) (.inr y)

theorem stays {G : Vertex → Vertex → Prop} {x y : Vertex}
    (w : Travel (extendGraph G D) (.inl x) (.inl y) k) : Travel G x y k := by
  induction k generalizing x with
  | zero => cases w;exact .nil _
  | succ k ih =>
    cases w with
    | step i p => cases i with | old h => exact .step h (ih p)

theorem lift {G : Vertex → Vertex → Prop} {x y : Vertex} (w : Travel G x y k) :
    Travel (extendGraph G D) (.inl x) (.inl y) k := by
  induction w with
  | nil => exact .nil _
  | step i _ ih => exact .step (.old i) ih

theorem serve {G : Vertex → Vertex → Prop} :
    (∀ d∈demands N D, ∃ k, Travel (extendGraph G D) d.1 d.2 k) ↔
    (∀ c∈List.range N, ∃ k, Travel G (src c) (dst c) k) := by
  constructor
  · intro q c i
    obtain ⟨k,w⟩ := q _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,i,rfl⟩))
    exact ⟨k,stays w⟩
  intro q d m
  rcases List.mem_append.mp m with i|i
  · obtain ⟨c,j,rfl⟩ := List.mem_map.mp i
    obtain ⟨k,w⟩ := q c j
    exact ⟨k,lift w⟩
  obtain ⟨e,j,rfl⟩ := List.mem_map.mp i
  exact ⟨1,.step (.new j) (.nil _)⟩

def slots (N : Nat) := (List.range N).map (fun i => (li i,lo i)) ++
    (List.range N).map (fun i => (ri i,ro i))
def nodes (N : Nat) := (List.range N).flatMap (fun i => [src i,dst i,li i,lo i,ri i,ro i])

theorem counts (N : Nat) :
    (slots N).length=2*N ∧ (nodes N).length=6*N := by
  constructor
  · simp [slots,Nat.two_mul]
  suffices ∀ l : List Nat, (l.flatMap (fun i => [src i,dst i,li i,lo i,ri i,ro i])).length=
      6*l.length by simpa [nodes] using this (List.range N)
  intro l
  induction l with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons (a:=i) (as:=l),Nat.mul_succ,
      Nat.add_comm];rfl

theorem inside (z : Uniform s N b) {x y : Vertex} (a : EdgeOf s x y) :
    x∈nodes N ∧ y∈nodes N := by
  obtain ⟨e,i,h⟩ := a
  have ⟨l,r,c⟩ := z.bounded e i
  cases h <;> simp [nodes,l,r,c]
end Bridge.Clean.Matching
