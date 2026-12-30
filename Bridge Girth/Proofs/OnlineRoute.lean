import OnlineGame
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}

inductive Trail (B H : List (V × V)) : V → V → List (V × V) → Prop where
| stop {x y : V} : Connect B x y → Trail B H x y []
| go {x a b y : V} {w : List (V × V)} : Connect B x a → (a,b)∈H → Trail B H b y w → Trail B H x y ((a,b)::w)

theorem express (B : List (V × V)) (a : Connect H x y) : ∃ w, Trail B H x y w := by
  obtain ⟨w,p⟩ := a
  refine ⟨w,?_⟩
  induction p with
  | nil => exact .stop (stay _ _)
  | step e _ ih => exact .go (stay _ _) e ih

theorem Trail.pre (a : Trail B H x y w) (c : Connect B z x) : Trail B H z y w := by
  cases a with
  | stop b => exact .stop (c.join b)
  | go b e u => exact .go (c.join b) e u

theorem Trail.run (a : Trail B H x y w) (p : B⊆G) (q : w⊆G) : Connect G x y := by
  induction a with
  | stop b => exact b.grow p
  | go b _ _ ih =>
    obtain ⟨m,n⟩ := List.cons_subset.mp q
    exact (b.grow p).join ((direct m).join (ih n))

theorem Trail.fits (a : Trail B H x y w) : w⊆H := by
  induction a with
  | stop => simp
  | go _ m _ ih => exact List.cons_subset.mpr ⟨m,ih⟩

def BestRoute (B H : List (V × V)) (x y : V) (w : List (V × V)) :=
  Trail B H x y w ∧ ∀ v, Trail B H x y v → w.length≤v.length

theorem choose (B : List (V × V)) (a : Connect H x y) : ∃ w, BestRoute B H x y w := by
  obtain ⟨w,b⟩ := express B a
  obtain ⟨_,⟨v,h,rfl⟩,j⟩ := leastSize
    (fun i => ∃ v, Trail B H x y v ∧ v.length=i) w.length ⟨_,b,rfl⟩
  exact ⟨v,h,fun l u => j _ ⟨l,u,rfl⟩⟩

theorem tailBest (h : BestRoute B H x y ((a,b)::w)) : BestRoute B H b y w := by
  obtain ⟨g,k⟩ := h
  cases g with
  | go u e v => exact ⟨v,fun l z => Nat.le_of_succ_le_succ (k _ (.go u e z))⟩

theorem save (h : Trail B H x y w) (m : z∈w.map Prod.snd) (p : Connect B a z) :
    ∃ v, Trail B H a y v ∧ v.length<w.length := by
  induction h with
  | stop => simp at m
  | go u e v ih =>
    rcases List.mem_cons.mp m with rfl|j
    · exact ⟨_,v.pre p,Nat.lt_succ_self _⟩
    obtain ⟨l,b,d⟩ := ih j
    exact ⟨l,b,Nat.lt_succ_of_lt d⟩

end Bridge.Clean.Distance.Online
