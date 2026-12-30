import NetworkLP
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
open Hop Hop.Core Distance Distance.Online
variable {C : List (Link P V W)} {a u : Node P V W}

variable {cs : List I} {points : List (I × V)} {n B loss target price : Nat}

theorem construct (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (p : 0<t) (q : Covered s color cs points) (l : Cut.Disjoint L)
    (h : Robust cs ws L t loss) (eq : cs.length=ws.length)
    (c : ∀ r∈ps, mass s Prod.fst r ≤ B) (nw : ws.Nodup)
    (sup : ∀ i j y, L i j y → y∈ws)
    (fit : 2*(vs.length*ws.length)+2*ps.length≤n)
    (margin : 16 * (price * ps.length) <
      ((target+1)*t) * (points.length - (vs.length*loss + ps.length*t + B*target))) :
    ∃ (f : W → V → Prop) (ds : List P), target<ds.length ∧ Gap (Arc s E color L t f) ds n (vs.length*ws.length) t price := by
  obtain ⟨del,big,_,low⟩ := Cut.sparsity d a g p q l h eq c target price margin
  let ds := select ps (Connected s E color L t del)
  change target < ds.length at big
  refine ⟨del,ds,big,space d sup (fun _ i => (sel.mp i).1) fit,sub.nodup d.labels,
    by omega,p,fun _ i => (intact d).mpr (sel.mp i).2,?_,?_⟩
  · intro r _ k b w
    obtain ⟨v,z,u,_⟩ := decode w
    exact claim58 d a g p l u
  intro C lt
  have le := remaining (f:=del) (color:=color) (L:=L) (t:=t) d C
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le _))
    (Nat.lt_of_lt_of_le (low _ (Nat.lt_of_le_of_lt le lt))
      (Nat.mul_le_mul_left _ (charge d.vertices nw C)))
end Bridge.Clean.Network
