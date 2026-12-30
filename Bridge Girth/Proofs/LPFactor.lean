import LPColumn
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}
open Network Node Dye
variable {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P}
    {key : X → P × List (Link P V W)} {l z : List X} {rs : List P} {K : Nat}
variable {L : Stream P V W} {con : Bool}

variable {n T : Nat}

def Guarantee (R : Type) [Field R] [LE R] (con : Bool) (n K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P},
    Exact G (Term ds) n → ds.Nodup → 0<ds.length → (∀ r∈ds, reaches G [] r) →
    ∀ L : Stream P V W, Complete G ds L → ∀ r∈ds, ∀ u, OnPaths R ds L r con u →
    (∀ v, OnPaths R ds L r con v → amount v (goal L con)≤amount u (goal L con)) →
    ∃ C : List (Link P V W),
      (if con then count ds (reaches G C)<ds.length else ∀ r∈ds, ¬reaches G C r) ∧
      (C.length:R)≤((if con then K*(ds.length-count ds (reaches G C)) else K : Nat):R)*
        amount u (goal L con)

theorem transfer (h : Guarantee R con n K) (e : Exact G (Term ds) n)
    (nd : ds.Nodup) (pos : 0<ds.length) (serve : ∀ r∈ds, reaches G [] r) :
    ∃ C : List (Link P V W),
      (if con then count ds (reaches G C)<ds.length else ∀ r∈ds, ¬reaches G C r) ∧
      Nonempty (Witness R G ds con C.length
        (if con then K*(ds.length-count ds (reaches G C)) else K)) := by
  obtain ⟨L,p,a⟩ := finiteColumns e
  obtain ⟨r,i⟩ := List.exists_mem_of_ne_nil ds (List.length_pos_iff.mp pos)
  obtain ⟨v,w,u⟩ := best (R:=R) p r con ds
  obtain ⟨C,c,b⟩ := h e nd pos serve L ⟨p,a⟩ r i v w u
  exact ⟨C,c,⟨⟨Idx P V W,coords L,cols L,useQ P V W,label r,v,L.length+1,
    coordND p,fun _ j => .tail _ j,by intro j m;rw [List.mem_singleton.mp m];exact .head _,
    colRoutes ⟨p,a⟩ r,w,b⟩⟩⟩

theorem paper (pn : 0<n) (opt : Offline.Opt n n T) (pos : 0<K)
    (h : Guarantee R false T K ∨ Guarantee R true T K) :
    T ≤ 2^44 * (n*((n.log2+1)*K)) := by
  apply full (R:=R) pn opt pos
  rcases h with a|a
  · left
    intro P V W G ds e d p s
    exact transfer a e d p s
  right
  intro P V W G ds e d p s
  exact transfer a e d p s
end Bridge.Clean.LP
