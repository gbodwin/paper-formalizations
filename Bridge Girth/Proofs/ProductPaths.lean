import ProductFinal
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}
variable {G : Node P V W → Node P V W → Prop} {ds : List P}
    {paid path : List (Link P V W)} {N price K : Nat}

inductive RouteList (G : Node P V W → Node P V W → Prop) :
    Node P V W → Node P V W → List (Link P V W) → Prop
| nil (a : Node P V W) : RouteList G a a []
| step {a u z : Node P V W} {l : List (Link P V W)} :
    G a u → RouteList G u z l → RouteList G a z ((a,u)::l)

def charged (e : Link P V W) := toll e.1=1

theorem tracked (h : RouteList G a u path) :
    Walk G a u path.length (count path charged) ∧ ∀ e∈path, G e.1 e.2 := by
  induction h with
  | nil => exact ⟨.nil _,by simp⟩
  | @step a u z R e _ ih =>
    have w := Walk.step e ih.1
    constructor
    · have eq : count ((a,u)::R) charged = toll a + count R charged := by
        cases a <;> simp [count,select,charged,toll,Nat.add_comm]
      rw [eq]
      exact w
    intro i m
    rcases List.mem_cons.mp m with rfl|j
    · exact e
    exact ih.2 i j

abbrev Stream (P V W : Type) := List (P × List (Link P V W))

structure Sends (G : Node P V W → Node P V W → Prop) (ds : List P)
    (F : Stream P V W) (b : Nat) : Prop where
  den : 0<b
  uses : ∀ i∈F, i.1∈ds ∧ RouteList G (.src i.1) (.dst i.1) i.2 ∧ i.2.Nodup
  load : ∀ e, count F (fun i => e∈i.2)≤b

theorem pays (g : Gap G ds T N t price) (i : r∈ds)
    (h : RouteList G (.src r) (.dst r) path) (nd : path.Nodup)
    (ch : ∀ e : Link P V W, G e.1 e.2 → charged e → e∈paid) :
    t≤total paid (fun e => flag (e∈path)) := by
  obtain ⟨w,u⟩ := tracked h
  rw [← g.feasible _ i _ _ w,flags]
  apply cardMap (f:=id) (sub.nodup nd)
  · intro e i
    obtain ⟨l,j⟩ := sel.mp i
    exact sel.mpr ⟨ch e (u _ l) j,l⟩
  exact fun _ _ _ _ e => e
end Bridge.Clean.Network
