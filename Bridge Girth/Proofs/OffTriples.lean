import OffOracle
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

namespace Three
/-- An edge in a bipartite graph with class c and endpoints a, b. -/
structure Row where
  c : Nat
  a : Nat
  b : Nat

inductive Node
| source (i : Nat)
| left (i : Nat)
| right (i : Nat)

inductive Edge3 (S : Row → Prop) : Edge Row Node
| first {e : Row} : S e → Edge3 S e (.source e.c) (.left e.a)
| last {e : Row} : S e → Edge3 S e (.left e.a) (.right e.b)
| both {e : Row} : S e → Edge3 S e (.source e.c) (.right e.b)

structure Induced (S : Row → Prop) : Prop where
  left : ∀ {e f}, S e → S f → e.c=f.c → e.a=f.a → e=f
  right : ∀ {e f}, S e → S f → e.c=f.c → e.b=f.b → e=f
  unique : ∀ {e f}, S e → S f → e.a=f.a → e.b=f.b → e=f
  cross : ∀ {e f g}, S e → S f → S g → e.c=f.c → f.a=g.a → e.b=g.b → e=f

variable {S : Row → Prop} {r : Row} {x y : Node}
theorem dag (S : Row → Prop) : DAG (Edge3 S) := by
  refine ⟨fun v => match v with | .source _ => 0 | .left _ => 1 | .right _ => 2,?_⟩
  intro q i j e
  cases e <;> simp

theorem prior (h : Prior (Edge3 S) (· ≠ ·) r x y) :
    x=y ∨ (∃ q, q≠r ∧ Edge3 S q x y) ∨ ∃ q t, q≠r ∧ t≠r ∧ S q ∧ S t ∧
      x=.source q.c ∧ q.a=t.a ∧ y=.right t.b := by
  induction h with
  | same => exact .inl rfl
  | @step z w t _ ne e ih =>
    rcases ih with eq|⟨q,d,u⟩|⟨q,i,_,_,_,_,_,_,eq⟩
    · subst_vars;exact .inr (.inl ⟨_,ne,e⟩)
    · right;right
      cases u with
      | first a =>
        generalize eq : Node.left q.a = y' at e
        cases e <;> try contradiction
        rename_i b
        exact ⟨q,_,d,ne,a,b,rfl,Node.left.inj eq,rfl⟩
      | last a =>
        generalize eq : Node.right q.b = y' at e
        cases e <;> contradiction
      | both a =>
        generalize eq : Node.right q.b = y' at e
        cases e <;> contradiction
    subst_vars
    generalize eq : Node.right i.b = y' at e
    cases e <;> contradiction

theorem safe (s : Induced S) : Absolute (Edge3 S) := by
  intro r x y e h
  rcases prior h with eq|⟨q,d,u⟩|⟨q,t,d,_,a,b,k,l,m⟩
  · cases e <;> contradiction
  · suffices ∀ {a b c v}, Edge3 S r a b → Edge3 S q c v → a=c → b=v → False from
      this e u rfl rfl
    intro a b c v j k eq f
    cases j <;> cases k <;> try contradiction
    · exact d (s.left (by assumption) (by assumption) (Node.source.inj eq).symm (Node.left.inj f).symm)
    · exact d (s.unique (by assumption) (by assumption) (Node.left.inj eq).symm (Node.right.inj f).symm)
    exact d (s.right (by assumption) (by assumption) (Node.source.inj eq).symm (Node.right.inj f).symm)
  cases e <;> try contradiction
  exact d (s.cross (by assumption) a b (Node.source.inj k) l (Node.right.inj m)).symm
end Three
end Bridge.Clean.Offline
