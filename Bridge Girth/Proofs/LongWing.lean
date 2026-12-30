import IterWindow
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Six
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}

def ahead (s : Rows P V) (E : Edge P V) (t a q : P) :=
  ∃ u, joint s a t u ∧ ∀ y, joint s q t y → E t u y

structure Wide (F : Levels s E A b h) (x : V) (q a t : P) : Prop where
  qt : A q t
  atime : A a t
  ne : q ≠ a
  m : joint s q a x
  n : joint s q t x
  qcore : core F q t x
  acore : core F a t x
  longer : ahead s E t a q

structure Pair (F : Levels s E A b h) (q a t r : P) (x y : V) : Prop where
  first : Wide F x q a t
  second : good F y q t r
  dir : E q x y

theorem cover (L : Law E A s k) (hk : 3 ≤ k)
    (qt : A q t) (at' : A a t) (ne : q ≠ a)
    (m : joint s q a x) (n : joint s q t x) (B : bracket s E q t x u v)
    (mz : joint s q a z) : E q u z ∧ E q z v := by
  rcases L.ord.total _ _ ne with h|h
  · exact enclose L hk h at' m n B mz
  exact otherPivot L hk h qt ⟨m.2,m.1⟩ ⟨mz.2,mz.1⟩ n B

theorem span (L : Law E A s k) (hk : 3 ≤ k)
    (g : Wide F x q a t) (B : bracket s E a t x u v)
    (mz : joint s q a z) : E a u z ∧ E a z v :=
  cover L hk g.atime g.qt g.ne.symm ⟨g.m.2,g.m.1⟩ ⟨g.m.2,g.n.2⟩ B ⟨mz.2,mz.1⟩

theorem before (L : Law E A s k) (hk : 3 ≤ k) (g : Wide F x q a t)
    (m : joint s q t y) (e : E q x y)
    (n : joint s q a z) : E q z y := by
  obtain ⟨u,_,B,_⟩ := g.qcore
  exact (cover L hk g.qt g.atime g.ne g.m g.n ⟨B.1,m,B.2.2.1,e⟩ n).2

theorem direct (L : Law E A s k) (hk : 3 ≤ k) (m : Pair F q a t r x y) :
    Gate s E q a y [t] := by
  have g := m.first
  obtain ⟨l,_,B,_⟩ := g.acore
  obtain ⟨w,c,early⟩ := g.longer
  have ax : joint s a t x := ⟨g.m.2,g.n.2⟩
  have xw : E a x w := by
    have wt := early _ g.n
    have ne : x ≠ w := fun e => L.sys.irr (e ▸ wt : E t w w)
    exact (L.sys.total g.m.2 c.1 ne).resolve_right (fun e => distinct L g.atime (L.own e wt))
  have yx := back L g.qt g.n m.second.2.2.1 m.dir
  have yl := L.sys.trans yx (back L g.atime B.1 ax B.2.2.1)
  exact ⟨l,w,.step yl .nil,.step (early _ m.second.2.2.1) .nil,
    fun _ z => span L hk g ⟨B.1,c,B.2.2.1,xw⟩ z⟩

end Bridge.Clean.Time.Nest.Scale.Six
