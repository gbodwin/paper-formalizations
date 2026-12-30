import LPFactor
set_option autoImplicit false
namespace Bridge.Clean.Paths
open Offline Flow
open scoped Classical
variable {V : Type} {G Y : V → V → Prop} {x y z : V}
    {d : V × V} {b n p k N T K : Nat} {l : List (V × V)}
open Origin Hop Hop.Core
variable {P : Type} {s : Rows P V} {ps : List P} {vs xs : List V}
    {E : Edge P V} {r h : P} {m D H : Nat}

variable {A : V ⊕ V → V ⊕ V → Prop}

theorem subback (subgraph : ∀ ⦃i j⦄, A i j → Graph E s xs i j)
    (w : Travel A (.inl z) (.inr x) m) :
    ∃ r y j, m=j+1 ∧ x∈xs ∧ inc s r x ∧ Exit E s r y ∧ A (.inl y) (.inr x) ∧
      Travel (fun v w => unionNet E v w ∧ A (.inl v) (.inl w)) z y j := by
  induction m generalizing z with
  | zero => cases w
  | succ k ih =>
    cases w with
    | step o w =>
      cases subgraph o with
      | move h =>
        obtain ⟨r,y,j,e,i,u,t,l,p⟩ := ih w
        exact ⟨r,y,j+1,by omega,i,u,t,l,.step ⟨h,o⟩ p⟩
      | leave i u t =>
        cases w with
        | nil => exact ⟨_,_,0,rfl,i,u,t,o,.nil _⟩
        | step e _ => cases subgraph e

theorem copy (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (u : inc s r x) (j : inc s r z)
    (w : Travel (fun v w => unionNet E v w ∧ Y v w) x z m) :
    Travel (fun v w => NextEdge E r v w ∧ Y v w) x z m := by
  induction w with
  | nil => exact .nil _
  | step o b ih =>
    obtain ⟨⟨q,h⟩,e⟩ := o
    have eq := Offline.canonical d a g u j h.1 (b.lift (fun _ _ i => by
      obtain ⟨⟨t,f⟩,_⟩ := i
      exact ⟨t,f.1⟩))
    subst q
    exact .step ⟨h,e⟩ (ih (d.sys.support h.1).2 j)

theorem serves68 (c : Origin.Result E s ps vs xs n p T H D)
    (a : Absolute E) (g : DAG E) (subgraph : ∀ ⦃i j⦄, A i j → Graph E s xs i j)
    (w : Travel A (.inl x) (.inr x) m) :
    ∃ r∈select ps (fun r => inc s r x), ∃ y j, Exit E s r y ∧
      Travel (fun v w => NextEdge E r v w ∧ A (.inl v) (.inl w)) x y j ∧
      A (.inl y) (.inr x) ∧ m=j+1 ∧ mass s Prod.fst r≤m ∧ H≤1048576*m := by
  obtain ⟨r,y,j,rfl,i,u,e,b,v⟩ := subback subgraph w
  have d := c.data
  have le := (fullLength d a g c.first i u e (v.lift fun _ _ h => h.1)).2
  have z := d.row _ u
  exact ⟨r,sel.mpr ⟨z,u⟩,y,j,e,copy d a g u e.1 v,b,rfl,le,
    Nat.le_trans (c.rows.bound _ z).1 (Nat.mul_le_mul_left _ le)⟩
end Bridge.Clean.Paths

namespace Bridge.Clean.Paths
open Offline Origin Hop Hop.Core
variable {V P : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs xs : List V}
    {x y : V} {r h : P} {n p T H D m : Nat}

theorem starts68 (c : Origin.Result E s ps vs xs n p T H D)
    (a : Absolute E) (g : DAG E) (i : x∈xs) (big : 1048576<H) (u : inc s r x) :
    ∃ z y j, Exit E s r y ∧ NextEdge E r x z ∧ Travel (NextEdge E r) z y j ∧
      H≤2097152*(j+1) ∧ ∀ h, inc s h x → inc s h z → r=h := by
  obtain ⟨y,j,e,w⟩ := supply c.data c.first i u
  obtain ⟨b,l⟩ := fullLength c.data a g c.first i u e w
  have bnd := Nat.le_trans (c.rows.bound _ (c.data.row _ u)).1 (Nat.mul_le_mul_left _ l)
  cases b with
  | nil => omega
  | step f t =>
    refine ⟨_,_,_,e,f,t,by omega,fun h o q => Classical.byContradiction fun ne => ?_⟩
    have eq := disjoint a c.first i u o ne (c.data.sys.support f.1).2 q
    have := c.data.rise f.1
    rw [eq] at this
    omega
end Bridge.Clean.Paths
