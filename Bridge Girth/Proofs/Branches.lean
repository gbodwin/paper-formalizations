import LowCount
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

inductive Reach (F : Levels s E A b h) (q a : P) : Nat → P → Prop where
  | zero : Reach F q a 0 a
  | push {t r : P} {x : V} {n : Nat} : Reach F q a n t → exitAt F x q t r →
      Reach F q a (n+1) r

theorem Reach.split (p : Reach F q a (n+1) r) :
    ∃ t x, exitAt F x q a t ∧ Reach F q t n r := by
  induction n generalizing r with
  | zero =>
    cases p with
    | push h f => cases h; exact ⟨_,_,f,.zero⟩
  | succ n ih =>
    cases p with
    | push h f =>
      obtain ⟨_,_,e,g⟩ := ih h
      exact ⟨_,_,e,.push g f⟩

theorem Reach.prior (o : Strict A) (p : Reach F q a n r) (rj : A r j) : A a j := by
  induction p with
  | zero => exact rj
  | push _ f ih => exact ih (o.trans _ _ _ f.1.2.1 rj)

theorem Reach.later (o : Strict A) (p : Reach F q a n r) (qa : A q a) : A q r := by
  induction p with
  | zero => exact qa
  | push _ f _ => exact o.trans _ _ _ f.1.1 f.1.2.1

def Shield (F : Levels s E A b h) (q j : P) (u v : V) (N : Nat) (a : P) :=
  ∀ n t, Reach F q a n t → n ≤ N → A t j → Pen s E q t u v

def Trail (A : P → P → Prop) (q j a : P) (l : List P) :=
  l.Nodup ∧ (∀ p ∈ l, A a p ∧ A p j) ∧ A q a ∧ A a j

def Touch (s : Rows P V) (E : Edge P V) (q a : P) (Y : V) (l : List P) :=
  Access s E q a Y l ∨ (l=[] ∧ joint s q a Y)

theorem stride (L : Law E A s k) (hk : 3 ≤ k)
    (g : good F x q a t) (G : Touch s E q a Y l) :
    Access s E q t Y (l++[a]) := by
  obtain ⟨qa,at',m,n,_,i,j,C,_⟩ := g
  have c : joint s a t x := ⟨m.2,n.2⟩
  refine ⟨j,i,x,?_,?_,n,back L at' c C.2.1 C.2.2.2, back L at' C.1 c C.2.2.1⟩
  · rcases G with ⟨d,e,w,go,_,mw,dw,_⟩|⟨rfl,mY⟩
    · exact go.append (L.sys.trans dw (otherPivot L hk qa at' m mw c C).2)
    exact .step (otherPivot L hk qa at' m mY c C).2 .nil
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  rcases G with ⟨d,e,w,_,ret,mw,_,we⟩|⟨rfl,mY⟩
  · exact .step (L.sys.trans (otherPivot L hk qa at' m mw c C).1 we) ret
  exact .step (otherPivot L hk qa at' m mY c C).1 .nil

theorem opened (G : Gate s E q a Y l) (m : joint s q a x) : Touch s E q a Y l := by
  obtain ⟨d,e,f,g,w⟩ := G
  exact .inl ⟨d,e,x,f,g,m,w _ m⟩

end Bridge.Clean.Time.Nest.Scale.Iter
