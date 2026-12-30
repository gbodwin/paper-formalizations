import PriceLists
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}


def words (l : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: (l.flatMap fun x => (words l n).map (x::·))

theorem includes {a l : List X} (s : a ⊆ l) (le : a.length≤n) :
    a ∈ words l n := by
  induction n generalizing a with
  | zero => simp at le; simp [le,words]
  | succ n ih =>
    cases a with
    | nil => simp [words]
    | cons x a =>
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,s List.mem_cons_self,
        List.mem_map.mpr ⟨a,ih (List.cons_subset.mp s).2 (by simp at le; omega),rfl⟩⟩)

theorem one (U : Units R) (w : X → R) (a : X) : value U w [a] = w a := by
  change U.add (w a) U.zero=_
  rw [U.commute,U.left]

theorem natSum (v : X → Int) {a l : List X}
    (pos : ∀ x ∈ l, 0<v x) (s : a ⊆ l) :
    (a.map v).sum = ((a.map (fun x => (v x).toNat)).sum:Nat) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have h := pos x (s List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,ih (List.cons_subset.mp s).2,Int.natCast_add]
    omega

def Preserves (U : Units R) (w : X → R) (v : X → Nat) (l : List X) (n : Nat) :=
  ∀ ⦃a b : List X⦄, a ⊆ l → b ⊆ l → a.length≤n → b.length≤n →
    U.lt (value U w a) (value U w b) → (a.map v).sum < (b.map v).sum

theorem compress (U : Units R) (w : X → R) (l : List X) (n : Nat)
    (pos : ∀ x ∈ l, U.lt U.zero (w x)) :
    ∃ v : X → Nat, (∀ x ∈ l, 0 < v x) ∧ Preserves U w v l (n+1) := by
  let all := words l (n+1)
  let tests := select (all.flatMap (fun a => all.map (Prod.mk a)))
    (fun z => U.lt (value U w z.1) (value U w z.2))
  obtain ⟨v,ok⟩ := transferTest (U := U) (l := tests) w (fun _ h => (sel.mp h).2)
  have p : ∀ a b : List X, a ⊆ l → b ⊆ l → a.length≤n+1 → b.length≤n+1 →
      U.lt (value U w a) (value U w b) → (a.map v).sum < (b.map v).sum := by
    intro a b s t i j h
    exact Int.sub_pos.mp (ok (a,b) (sel.mpr ⟨List.mem_flatMap.mpr
      ⟨_,includes s i,List.mem_map.mpr ⟨_,includes t j,rfl⟩⟩,h⟩))
  have positive : ∀ x ∈ l, 0<v x := by
    intro x m
    have h := p [] [x] (by simp) (by simp [m]) (by simp) (by simp)
      (by rw [one]; exact pos x m)
    simpa using h
  refine ⟨fun x => (v x).toNat,fun x m => by have := positive x m; change 0 < (v x).toNat; omega,?_⟩
  intro a b s t i j h
  have g := p a b s t i j h
  rw [natSum v positive s,natSum v positive t] at g; exact Int.ofNat_lt.mp g

end Bridge.Clean.Hop.Core
