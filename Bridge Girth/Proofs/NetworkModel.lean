import JoinGap
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}

inductive Node (P V W : Type) where
| src (r : P)
| dst (r : P)
| inp (y : W) (x : V)
| out (y : W) (x : V)

open Node
abbrev Link (P V W : Type) := Node P V W × Node P V W

inductive Arc (s : Rows P V) (E : Edge P V) (color : P → I)
    (L : I → Nat → W → Prop) (t : Nat) (f : W → V → Prop) : Node P V W → Node P V W → Prop
| enter {r : P} {y : W} {x : V} : inc s r x → L (color r) 0 y → Arc s E color L t f (.src r) (.inp y x)
| gate {y : W} {x : V} : (∃ r, inc s r x) → (∃ i j, L i j y) → ¬ f y x →
    Arc s E color L t f (.inp y x) (.out y x)
| step {y z : W} {x v : V} {q : P} {j : Nat} : E q x v → j+1<t → L (color q) j y → L (color q) (j+1) z →
    Arc s E color L t f (.out y x) (.inp z v)
| exit {r : P} {y : W} {x : V} : inc s r x → L (color r) (t-1) y → Arc s E color L t f (.out y x) (.dst r)

def toll : Node P V W → Nat
| inp _ _ => 1
| _ => 0

inductive Walk (G : Node P V W → Node P V W → Prop) :
    Node P V W → Node P V W → Nat → Nat → Prop
| nil (v) : Walk G v v 0 0
| step {a u v : Node P V W} {k b : Nat} : G a u → Walk G u v k b → Walk G a v (k+1) (toll a + b)

def tag : Link P V W → Option (V × W)
| (inp y x,_) | (out y x,_) | (src _,inp y x) => some (x,y)
| _ => none

def erase (C : List (Link P V W)) (y : W) (x : V) := some (x,y) ∈ C.map tag

theorem charge (nd : vs.Nodup) (nw : ws.Nodup) (C : List (Link P V W)) :
    cost ws vs (erase C) ≤ C.length := by
  let F := fun x => select ws (fun y => erase C y x)
  change total vs (fun x => (F x).length) ≤ _
  rw [← Sampling.size,← List.length_map (f:=tag) (as:=C)]
  apply cardMap (f:=some) (tableND nd (fun _ _ => sub.nodup nw))
  · exact fun _ i => (sel.mp (member.mp i).2).2
  exact fun _ _ _ _ e => Option.some.inj e

def after (G : Node P V W → Node P V W → Prop) (C : List (Link P V W)) :=
  fun a u => G a u ∧ (a,u) ∉ C
end Bridge.Clean.Network
