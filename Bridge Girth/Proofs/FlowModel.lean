import Density
set_option autoImplicit false
namespace Bridge.Clean.Flow
open scoped Classical
open Offline Offline.Three Offline.Forest Offline.Forest.Vertex Matching
variable {V : Type} {G Y : V → V → Prop} {d : V × V} {b n p k N T K : Nat}
    {s : List Row} {D : Pad} {v : List (V × V)}

abbrev Net (V : Type) := V → V → Prop

/-- Multiplying a rational solution by b, one occurrence of a branch is
one unit of flow. A route may be specified by a subgraph supporting it.
Counting that whole subgraph can only overestimate the path load. -/
def Send (G : Net V) (cap : V → V → Nat) (b : Nat) (d : V × V) :=
  ∃ F : List (Net V), F.length=b ∧
    (∀ f∈F, ∃ k, Travel (fun x y => G x y ∧ f x y) d.1 d.2 k) ∧
    ∀ x y, count F (fun f => f x y)≤cap x y

def Buys (G Y : Net V) (D : List (V × V)) :=
  ∀ d∈D, ∃ k, Travel (fun x y => G x y ∧ Y x y) d.1 d.2 k

noncomputable def price (v : List (V × V)) (cap : V → V → Nat) :=
  Dye.total v (fun e => cap e.1 e.2)

noncomputable def cost (v : List (V × V)) (Y : Net V) :=
  count v (fun e => Y e.1 e.2)

/-- A primal gap certificate for the path-flow LP on unit-cost slots
and free remaining arcs. Vertices outside the support can be isolated. -/
structure Cert (G : Net V) (nodes : List V) (D pay : List (V × V))
    (cap : V → V → Nat) (n p b T K : Nat) : Prop where
  size : nodes.length≤n
  ends : ∀ x y, G x y → x∈nodes ∧ y∈nodes
  pairs : D.Nodup
  number : D.length=p
  covered : ∀ d∈D, d.1∈nodes ∧ d.2∈nodes ∧ d.1≠d.2
  denom : 0<b
  positive : 0<price pay cap
  fractional : ∀ d∈D, Send G cap b d
  integral : ∀ Y, Buys G Y D → (T*price pay cap)^2 ≤ n^3*(K*(cost pay Y*b))^2

def Gap (n p T K : Nat) := ∃ (V : Type) (G : Net V) (nodes : List V) (D pay : List (V × V)) (cap : V → V → Nat) (b : Nat),
    Cert G nodes D pay cap n p b T K

theorem use {x y : V} (w : Travel G x y k) (sub : ∀ a b, G a b → Y a b) :
    Travel Y x y k := by
  induction w with
  | nil => exact .nil _
  | step h _ ih => exact .step (sub _ _ h) ih

theorem direct {cap : V → V → Nat} (g : G d.1 d.2) (c : b≤cap d.1 d.2) :
    Send G cap b d := by
  let f := fun x y => x=d.1 ∧ y=d.2
  refine ⟨List.replicate b f,List.length_replicate,?_,?_⟩
  · intro a i
    have eq := (List.mem_replicate.mp i).2
    subst a
    exact ⟨1,.step ⟨g,rfl,rfl⟩ (.nil _)⟩
  intro x y
  by_cases eq : f x y
  · obtain ⟨rfl,rfl⟩ := eq
    exact Nat.le_trans sub.length_le (by rw [List.length_replicate];exact c)
  have empty : select (List.replicate b f) (fun a => a x y)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a i
    rw [(List.mem_replicate.mp i).2]
    simpa using eq
  unfold count;rw [empty];simp

theorem massOfMap {X Z : Type} (l : List X) (f : X → Z) (g : Z → Prop) :
    count (l.map f) g=count l (fun x => g (f x)) := by
  simp [count,select,List.filter_map,Function.comp_def]

theorem nested {X : Type} (l : List X) (f g : X → Prop) :
    count (select l f) g=count l (fun x => f x ∧ g x) := by
  unfold count select
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases a : f x <;> by_cases u : g x <;> simp [a,u]
end Bridge.Clean.Flow
