import LPCatalogue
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

abbrev Idx (P V W : Type) := Option (Column P V W)
def label (r : P) (x : Idx P V W) := x.getD (r,[])
def cols (L : Stream P V W) := L.map some
def goal (L : Stream P V W) (con : Bool) := if con then [Option.none] else cols L
def useQ (P V W : Type) : List (Idx P V W) := [Option.none]
def groups (ds : List P) (con : Bool) := if con then ds else []

def Complete (G : Node P V W → Node P V W → Prop) (ds : List P) (L : Stream P V W) :=
  L.Nodup ∧ ∀ i, i∈L ↔ ColumnOK G ds i

theorem colRoutes (a : Complete G ds L) (r : P) : Routes G ds (cols L) (label r) := by
  intro i h
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,v,k,_⟩ := (a.2 _).mp b
  exact ⟨u,v,k⟩

theorem coordND (h : L.Nodup) : (coords L).Nodup :=
  List.nodup_cons.mpr ⟨by simp,mapDistinct h (fun _ _ _ _ e => Option.some.inj e)⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem zeroSum (l : List X) : amount (fun _ => (0:R)) l=0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [amount,ih];grind

def OnPaths (R : Type) [Field R] [LE R] (ds : List P) (L : Stream P V W)
    (r : P) (con : Bool) (u : Idx P V W → R) :=
  Program (coords L) ((L.length+1:Nat):R) (edgeSets (cols L) (label r))
    (channels (cols L) (label r) (groups ds con)) (useQ P V W) u

theorem best (nd : L.Nodup) (r : P) (con : Bool) (ds : List P) :
    ∃ v, OnPaths R ds L r con v ∧
      ∀ w, OnPaths R ds L r con w → amount w (goal L con)≤amount v (goal L con) := by
  have sub : cols L ⊆ coords L := fun _ i => .tail _ i
  have ze : OnPaths R ds L r con (fun _ => 0) := by
    refine ⟨fun _ _ => ⟨Std.IsPreorder.le_refl _,natCast_nonneg⟩,?_,?_⟩
    · intro i _;rw [zeroSum];grind
    intro i _;rw [zeroSum,zeroSum];grind
  have l : ∀ i∈edgeSets (cols L) (label r), i ⊆ coords L := by
    intro i m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun _ b => sub (sel.mp b).1
  have g : ∀ i∈channels (cols L) (label r) (groups ds con), i ⊆ coords L := by
    intro i m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun _ b => sub (sel.mp b).1
  have z : useQ P V W ⊆ coords L := by
    intro i m;rw [List.mem_singleton.mp m];exact .head _
  have t : goal L con ⊆ coords L := by unfold goal;split;exact z;exact sub
  obtain ⟨v,_,_,p,h,_⟩ := rationalFlow (coordND nd) nat l g z t ze
  exact ⟨v,p,h⟩
end Bridge.Clean.LP
