import LastVertex68
set_option autoImplicit false
namespace Bridge.Clean.Paths
open Offline Flow
open scoped Classical
variable {V : Type} {G Y : V → V → Prop} {x y z : V}
    {d : V × V} {b n p k N T K : Nat} {l : List (V × V)}
open Origin Hop Hop.Core
variable {P : Type} {s : Rows P V} {ps : List P} {vs xs : List V}
    {E : Edge P V} {r h : P} {m D H : Nat}

inductive Graph (E : Edge P V) (s : Rows P V) (xs : List V) : V ⊕ V → V ⊕ V → Prop
| move {a b : V} : unionNet E a b → Graph E s xs (.inl a) (.inl b)
| leave {x y : V} {r : P} : x∈xs → inc s r x → Exit E s r y → Graph E s xs (.inl y) (.inr x)

theorem liftPath (i : x∈xs) (u : inc s r x) (e : Exit E s r y)
    (w : Travel (unionNet E) z y m) : Travel (Graph E s xs) (.inl z) (.inr x) (m+1) := by
  have a : Travel (Graph E s xs) (.inl z) (.inl y) m := by
    clear i u e
    induction w with
    | nil => exact .nil _
    | step o _ ih => exact .step (.move o) ih
  exact a.join (.step (.leave i u e) (.nil _))

theorem back (w : Travel (Graph E s xs) (.inl z) (.inr x) m) :
    ∃ r y j, m=j+1 ∧ x∈xs ∧ inc s r x ∧ Exit E s r y ∧ Travel (unionNet E) z y j := by
  induction m generalizing z with
  | zero => cases w
  | succ k ih =>
    cases w with
    | step o w =>
      cases o with
      | move h =>
        obtain ⟨r,y,j,e,i,u,t,p⟩ := ih w
        exact ⟨r,y,j+1,by omega,i,u,t,.step h p⟩
      | leave i u t =>
        cases w with
        | nil => exact ⟨_,_,0,rfl,i,u,t,.nil _⟩
        | step e _ => cases e

theorem lemma68 (c : Origin.Result E s ps vs xs n p T H D)
    (a : Absolute E) (g : DAG E) (i : x∈xs) :
    let L := select ps (fun r => inc s r x)
    (D≤1048576*L.length ∧ L.length≤D) ∧
    (∀ r∈L, ∃ y m, Exit E s r y ∧ Travel (NextEdge E r) x y m ∧
        Travel (Graph E s xs) (.inl x) (.inr x) (m+1)) ∧
    (∀ r∈L, ∀ h∈L, r≠h → ∀ y, inc s r y → inc s h y → y=x) ∧
    ∀ m, Travel (Graph E s xs) (.inl x) (.inr x) m →
      ∃ r∈L, ∃ y j, Exit E s r y ∧ Travel (NextEdge E r) x y j ∧
        m=j+1 ∧ mass s Prod.fst r≤m ∧ H≤1048576*m := by
  have d := c.data
  refine ⟨by rw [Sampling.dimCol d];exact c.columns.bound _ (c.sub i),?_,?_,?_⟩
  · intro r b
    have u := (sel.mp b).2
    obtain ⟨y,m,e,w⟩ := supply d c.first i u
    exact ⟨y,m,e,(fullLength d a g c.first i u e w).1,liftPath i u e w⟩
  · exact fun _ b _ l ne _ => disjoint a c.first i (sel.mp b).2 (sel.mp l).2 ne
  intro m w
  obtain ⟨r,y,j,rfl,_,u,e,v⟩ := back w
  obtain ⟨t,le⟩ := fullLength d a g c.first i u e v
  have z := d.row _ u
  exact ⟨r,sel.mpr ⟨z,u⟩,y,j,e,t,rfl,le,Nat.le_trans (c.rows.bound _ z).1
    (Nat.mul_le_mul_left _ le)⟩
end Bridge.Clean.Paths
