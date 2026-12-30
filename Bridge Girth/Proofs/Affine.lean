import Fraction
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Env (X R : Type) := X → R
abbrev Form (X R : Type) := Env X R → R
variable {u : Env X R} {f g : Form X R}

inductive Linear (xs : List X) : Form X R → Prop
| fixed {a : R} : Q a → Linear xs (fun _ => a)
| var {x : X} : x∈xs → Linear xs (fun u => u x)
| add {f g : Form X R} : Linear xs f → Linear xs g → Linear xs (fun u => f u + g u)
| mul {a : R} {f : Form X R} : Q a → Linear xs f → Linear xs (fun u => f u * a)

noncomputable def put (x : X) (u : Env X R) (a : R) : Env X R :=
  fun y => if y=x then a else u y

theorem value (h : Linear xs f) (q : ∀ y∈xs, Q (u y)) : Q (f u) := by
  induction h with
  | fixed a => exact a
  | var m => exact q _ m
  | add _ _ h k => exact h.add k
  | mul c _ h => exact h.mul c

theorem split (h : Linear (x::xs) f) :
    ∃ (c : R) (g : Form X R), Q c ∧ Linear xs g ∧ ∀ u v, f (put x u v)=v*c+g u := by
  induction h with
  | @fixed a q => exact ⟨0,_,Q.zero,.fixed q,by intros;grind⟩
  | @var y h =>
    by_cases e : y=x
    · subst y
      exact ⟨1,_,Q.one,.fixed Q.zero,by intros; simp [put];grind⟩
    have := (List.mem_cons.mp h).resolve_left e
    exact ⟨0,_,Q.zero,.var this,by intros; simp [put,e];grind⟩
  | add _ _ i j =>
    obtain ⟨c,r,q,l,b⟩ := i
    obtain ⟨d,s,p,m,e⟩ := j
    exact ⟨c+d,_,q.add p,.add l m,by intros;grind⟩
  | @mul a _ q _ i =>
    obtain ⟨c,r,p,l,b⟩ := i
    exact ⟨c*a,_,p.mul q,.mul q l,by intros;grind⟩

theorem plug (h : Linear (x::xs) f) (m : Linear xs g) :
    Linear xs (fun u => f (put x u (g u))) := by
  obtain ⟨c,r,p,l,b⟩ := split h
  simp only [b]
  exact .add (.mul p m) l
end Bridge.Clean.LP
