import OnlineRoute
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}

def Front : List V → V → V → Prop
| [],_,_ => False
| u::l,x,y => (u=x ∧ y∈l) ∨ Front l x y

def Clear (B : List (V × V)) (l : List V) :=
  ∀ ⦃x y⦄, Front l x y → ¬Connect B x y

theorem both (h : Front l x y) : x∈l ∧ y∈l := by
  induction l with
  | nil => cases h
  | cons u l ih =>
    rcases h with ⟨rfl,z⟩|j
    · exact ⟨.head _,.tail _ z⟩
    exact ⟨.tail _ (ih j).1,.tail _ (ih j).2⟩

theorem orderedPair (a : x∈l) (b : y∈l) (n : x≠y) : Front l x y ∨ Front l y x := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rcases List.mem_cons.mp a with rfl|m
    · exact .inl (.inl ⟨rfl,(List.mem_cons.mp b).resolve_left (Ne.symm n)⟩)
    rcases List.mem_cons.mp b with rfl|j
    · exact .inr (.inl ⟨rfl,m⟩)
    exact (ih m j).imp Or.inr Or.inr

theorem Clear.tail (h : Clear B (z::l)) : Clear B l := fun _ _ e => h (.inr e)

theorem Clear.nodup (h : Clear B l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons z l ih =>
    exact List.nodup_cons.mpr ⟨fun m => h (.inl ⟨rfl,m⟩) (stay _ _),ih h.tail⟩

theorem Clear.trans (h : Clear B l) (m : Front l x y) (n : Front l y z) :
    Front l x z := by
  induction l with
  | nil => cases m
  | cons u l ih =>
    rcases n with ⟨rfl,k⟩|b
    · apply False.elim
      apply (List.nodup_cons.mp h.nodup).1
      rcases m with d|d
      · exact d.2
      exact (both d).2
    rcases m with ⟨rfl,_⟩|a
    · exact .inl ⟨rfl,(both b).2⟩
    exact .inr (ih h.tail a b)

end Bridge.Clean.Distance.Online
