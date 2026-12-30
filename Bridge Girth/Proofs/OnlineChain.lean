import OnlineUpper
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

def chain (x : V) : List V → List (V × V)
| [] => []
| y::l => (x,y)::chain y l

def last (x : V) : List V → V
| [] => x
| y::l => last y l

theorem chainLen (x : V) (l : List V) : (chain x l).length=l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [chain,ih]

theorem arrives (x : V) (l : List V) : last x l∈x::l := by
  induction l generalizing x with
  | nil => exact .head _
  | cons y l ih => exact .tail _ (ih _)

theorem rowPath (x : V) (l : List V) : Connect (chain x l) x (last x l) := by
  induction l generalizing x with
  | nil => exact stay _ _
  | cons y l ih =>
    exact (direct (.head _)).join ((ih y).grow (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem points (h : e∈chain x l) : Front (x::l) e.1 e.2 := by
  induction l generalizing x with
  | nil => contradiction
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|a
    · exact .inl ⟨rfl,.head _⟩
    exact .inr (ih a)

theorem clean (a : Clear G (x::l)) : (chain x l ++ G).Nodup ↔ G.Nodup := by
  induction l generalizing x with
  | nil => simp [chain]
  | cons y l ih =>
    rw [chain,List.cons_append,List.nodup_cons,ih a.tail]
    refine ⟨And.right,fun nd => ⟨?_,nd⟩⟩
    intro k
    rcases List.mem_append.mp k with m|m
    · exact (List.nodup_cons.mp a.nodup).1 (both (points m)).1
    exact a (.inl ⟨rfl,.head _⟩) (direct m)

theorem inside (f : x::l⊆vs) : Within (chain x l) vs :=
  fun _ m => ⟨f (both (points m)).1,f (both (points m)).2⟩

end Bridge.Clean.Distance.Online
