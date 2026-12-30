import LinkAbsorb
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}

def Connect (G : List (V × V)) (x y : V) := ∃ w, Path G x y w

theorem stay (G : List (V × V)) (x : V) : Connect G x x := ⟨[],.nil _⟩
theorem direct (a : (x,y)∈G) : Connect G x y := ⟨_,.step a (.nil _)⟩
theorem Connect.join (a : Connect G x y) (b : Connect G y z) : Connect G x z := by
  obtain ⟨_,i⟩ := a
  obtain ⟨_,j⟩ := b
  exact ⟨_,i.join j⟩

theorem Connect.grow (a : Connect G x y) (b : G⊆H) : Connect H x y := by
  obtain ⟨_,i⟩ := a
  exact ⟨_,i.change (fun _ j => b (i.subset j))⟩

structure Offer (vs : List V) (G F : List (V × V)) (x y : V) : Prop where
  extendsOld : G⊆F
  nd : F.Nodup
  inside : Within F vs
  start : x∈vs
  finish : y∈vs
  possible : Connect F x y

structure Reply (F B H : List (V × V)) (x y : V) : Prop where
  keep : B⊆H
  legal : H⊆F
  nd : H.Nodup
  done : Connect H x y

def Small (B H : List (V × V)) (x y : V) :=
  ∀ K, B⊆K → K⊆H → Connect K x y → H⊆K

def Win (vs : List V) (k : Nat) : Nat → List (V × V) → List (V × V) → Prop
  | 0,_,B => B.length≤k
  | p+1,G,B => ∀ F x y, Offer vs G F x y →
      ∃ H, Reply F B H x y ∧ Win vs k p F H

def RP (vs : List V) (p k : Nat) := Win vs k p [] [] ∧ ∀ j, Win vs j p [] [] → k≤j

theorem smallReply (o : Offer vs G F x y) (b : B⊆G) :
    ∃ H, Reply F B H x y ∧ Small B H x y := by
  have g : Reply F B F x y := ⟨List.Subset.trans b o.extendsOld,List.Subset.refl _,o.nd,o.possible⟩
  obtain ⟨_,⟨H,a,rfl⟩,h⟩ := leastSize
    (fun i => ∃ H, Reply F B H x y ∧ H.length=i) F.length ⟨_,g,rfl⟩
  refine ⟨H,a,fun K c d f => ?_⟩
  let L := select H (fun e => e∈K)
  have u : Reply F B L x y := ⟨fun _ m => sel.mpr ⟨a.keep m,c m⟩,
    fun _ m => a.legal (sel.mp m).1,sub.nodup a.nd,
    f.grow (fun _ m => sel.mpr ⟨d m,m⟩)⟩
  have z : L=H := sub.eq_of_length_le (h _ ⟨L,u,rfl⟩)
  intro e t
  exact (sel.mp (show e∈L from z.symm ▸ t)).2

end Bridge.Clean.Distance.Online
