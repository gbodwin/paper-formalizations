import GapChannel
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l : List P}

def active (F : Levels s E A b h) (f : P → Nat) (q t : P) (x : V) :=
  f t=1 ∧ ∃ a, f a=0 ∧ Wide F x q a t

theorem connect (L : Time.Law E A s k) (hk : 3≤k)
    (act : active F f q t x) (m : joint s q t y) :
    Seen (channel s E q f) (now A t) x y := by
  obtain ⟨red,a,blue,g⟩ := act
  obtain ⟨i,_,B,_⟩ := g.acore
  obtain ⟨w,c,early⟩ := g.longer
  have xw : E a x w := by
    have wt := early _ g.n
    have ne : x ≠ w := fun e => L.sys.irr (e ▸ wt : E t w w)
    exact (L.sys.total g.m.2 c.1 ne).resolve_right (fun e => distinct L g.atime (L.own e wt))
  have all : ∀ u, joint s q a u → E a u w :=
    fun _ z => (Six.span L hk g ⟨B.1,c,B.2.2.1,xw⟩ z).2
  exact ⟨[a,t],.step (.inl ⟨blue,g.m,all⟩) (.step (.inr ⟨red,m,early⟩) .nil),
    by intro p u; rcases List.mem_cons.mp u with rfl|u
       · exact .inr g.atime
       exact .inl (List.mem_singleton.mp u)⟩

theorem touched (g : active F f q t x) : joint s q t x := by
  obtain ⟨_,_,_,a⟩ := g
  exact a.n

noncomputable def pts (s : Rows P V) (vs : List V) (q : P) := select vs (inc s q)

def persists (s : Rows P V) (E : Edge P V) (A : P → P → Prop) (vs : List V)
    (f : P → Nat) (rank : V → Nat) (q t : P) (x : V) :=
  stays (channel s E q f) A (pts s vs q) rank t x

theorem unique (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    {rank : V → Nat} (inj : Distinguish vs rank)
    (ax : active F f q t x) (ay : active F f q t y)
    (sx : persists s E A vs f rank q t x) (sy : persists s E A vs f rank q t y) : x=y := by
  have L := Time.law D o (free 3) (by omega)
  obtain ⟨u,c,i⟩ := sx
  obtain ⟨v,d,j⟩ := sy
  have m : Same (channel s E q f) (now A t) x y :=
    ⟨connect L (by decide) ax (touched ay),connect L (by decide) ay (touched ax)⟩
  have eq := inj u (sel.mp i.1).1 v (sel.mp j.1).1 (Nat.le_antisymm
    (i.2.2 _ j.1 (m.trans j.2.1)) (j.2.2 _ i.1 (Same.trans m.symm i.2.1)))
  subst v
  exact singleOld D o free (touched ax).2 (touched ay).2 (c.2.1.trans d.2.1.symm)

end Bridge.Clean.Hop.Gap
