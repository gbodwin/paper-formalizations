import Serving68
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind Offline Flow Flow.Join
open scoped Classical
variable {R I V : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {G : Net V} {x y : V} {vs : List V} {L : List I} {u : I → R} {cap : V → R}
    {S : I → V → Prop} {A B : I → Prop}

noncomputable def used (L : List I) (u : I → R) (A : I → Prop) :=
  amount (fun i => if A i then u i else 0) L

theorem monotone (p : ∀ i∈L, 0≤u i) (f : ∀ i∈L, A i → B i) :
    used L u A ≤ used L u B := by
  unfold used
  induction L with
  | nil => exact Std.IsPreorder.le_refl _
  | cons i l ih =>
    have a := ih (fun _ m => p _ (.tail _ m)) (fun _ m => f _ (.tail _ m))
    have b := p i (.head _)
    have c := f i (.head _)
    rw [amount,amount]
    split <;> split <;> grind

def joinCap (cap : V → R) (a : V × Bool) (_ : V × Bool) :=
  if a.2 then 1 else cap a.1

theorem support66 (p : ∀ i∈L, 0≤u i) (total : amount u L=1)
    (route : ∀ i∈L, Join.Route G vs (S i) x y)
    (load : ∀ v, used L u (fun i => S i v)≤cap v) :
    ∃ F : I → List ((V × Bool) × (V × Bool)),
      (∀ i∈L, Paths.Route (Split G vs) (x,false) (y,true) (F i) ∧ Paths.Simple (F i) (y,true)) ∧
      ∀ a b, used L u (fun i => (a,b)∈F i)≤joinCap cap a b := by
  have pick : ∀ i, ∃ l, i∈L →
      Paths.Route (Split G vs) (x,false) (y,true) l ∧ Paths.Simple l (y,true) ∧
      ∀ e∈l, token (S i) e.1 e.2 := by
    intro i
    by_cases m : i∈L
    · obtain ⟨_,w⟩ := forward (route i m)
      obtain ⟨l,a,t⟩ := Paths.simple w
      obtain ⟨r,z⟩ := Paths.projection a
      exact ⟨_,fun _ => ⟨r,t,z⟩⟩
    exact ⟨[],fun z => False.elim (m z)⟩
  let F := fun i => Classical.choose (pick i)
  have q := fun i => Classical.choose_spec (pick i)
  refine ⟨F,fun i m => ⟨(q i m).1,(q i m).2.1⟩,?_⟩
  intro a b
  unfold joinCap
  split
  · have z := monotone (A:=fun i => (a,b)∈F i) (B:=fun _ => True) p (fun _ _ _ => trivial)
    simpa only [used,↓reduceIte,total] using z
  next h =>
    exact Std.IsPreorder.le_trans _ _ _ (monotone p (fun i m e =>
      ((q i m).2.2 (a,b) e).resolve_left h)) (load _)
end Bridge.Clean.LP

namespace Bridge.Clean.LP
open Std Lean.Grind Offline Flow Flow.Join
open scoped Classical
variable {R V : Type} [Field R] {G : Net V} {vs pay : List V} {D : List (V × V)}
    {S : V → Prop} {cap : V → R}

theorem price66 (pay : List V) (cap : V → R) :
    amount (fun e => joinCap cap e.1 e.2) (pay.map join)=amount cap pay := by
  induction pay with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,amount,amount,ih];rfl

theorem buy66 (h : ∀ d∈D, Join.Route G vs S d.1 d.2) :
    Buys (Split G vs) (token S) (D.map Join.pair) ∧
      cost (pay.map join) (token S)=count pay S := by
  constructor
  · intro e i
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp i
    exact forward (h d m)
  rw [cost,massOfMap]
  simp [join,token]

theorem low66 {Y : Net (V × Bool)}
    (h : Buys (Split G vs) Y (D.map Join.pair)) :
    ∃ S, (∀ d∈D, Join.Route G vs S d.1 d.2) ∧ count pay S=cost (pay.map join) Y := by
  refine ⟨fun i => Y (i,false) (i,true),?_,?_⟩
  · intro d i
    obtain ⟨_,w⟩ := h _ (List.mem_map.mpr ⟨_,i,rfl⟩)
    exact Join.back w
  rw [cost,massOfMap]
  rfl
end Bridge.Clean.LP
