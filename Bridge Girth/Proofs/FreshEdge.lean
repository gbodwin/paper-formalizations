import Funnel
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

def fresh (F : Levels s E A b h) (q a : P) (m : Nat) (t : P) (x : V) :=
  ∀ r, Reach F q a m r → A r t → ¬ joint s q r x

theorem noRepeat (L : Law E A s k) (hk : 4 ≤ k)
    (p : Reach F q a m t) (e : exitAt F Y q t j)
    (w : Reach F q a n r) (rj : A r j) (lim : m+1+n+3 ≤ k)
    (rx : joint s q r x) (jx : joint s q j x) : x=Y := by
  obtain ⟨u,v,B,_⟩ := e.1.2.2.2.2.1
  by_cases d : x=Y
  · exact d
  have J := e.1.2.2.2.1
  rcases L.sys.total jx.1 J.1 d with f|f
  · have H : bracket s E q j Y x v := ⟨jx,B.2.1,f,B.2.2.2⟩
    exact False.elim (L.sys.irr (funnel L hk p e H w rj lim x rx).1)
  have H : bracket s E q j Y u x := ⟨B.1,jx,B.2.2.1,f⟩
  exact False.elim (L.sys.irr (funnel L hk p e H w rj lim x rx).2)

theorem staleOne (L : Law E A s k) (hk : 4 ≤ k)
    (p : Reach F q a m t) (lim : 2*m+3 ≤ k)
    (tx : joint s q t x) (ty : joint s q t y)
    (f : ¬fresh F q a m t x) (g : ¬fresh F q a m t y) : x=y := by
  cases p with
  | zero =>
    exact False.elim (f (by intro i h; cases h; intro d; exact False.elim (L.ord.irr _ d)))
  | @push i t Y m p e =>
    have W : ∀ {z}, joint s q t z → ¬fresh F q a (m+1) t z → z=Y := by
      intro z t0 fail
      apply Classical.byContradiction
      intro ne
      exact fail (fun _ w rj m => ne (noRepeat L hk p e w rj (by omega) m t0))
    exact (W tx f).trans (W ty g).symm

theorem oneParent (L : Law E A s k) (hk : 4 ≤ k) (lim : 2*m+3 ≤ k)
    (p : Reach F q a m t) (pt : Reach F q a m i)
    (g : exitAt F x q t r) (f : exitAt F y q i r)
    (ti : A t i) (hy : fresh F q a m i y) : False := by
  cases pt with
  | zero => cases p; exact L.ord.irr _ ti
  | push pre last =>
    obtain ⟨u,v,B,_⟩ := last.1.2.2.2.2.1
    obtain ⟨ux,xv⟩ := funnel L hk pre last B p ti (by omega) x g.1.2.2.1
    obtain ⟨l,w,C,_⟩ := f.1.2.2.2.2.1
    
    have xy : x ≠ y := fun h => hy _ p ti (h ▸ g.1.2.2.1)
    have rx := g.1.2.2.2.1
    rcases L.sys.total rx.1 f.1.2.2.1.1 xy with d|d
    · have H := (pen L (by omega) f.1 ⟨rx,C.2.1,d,C.2.2.2⟩ u B.1).1
      exact L.sys.irr (L.sys.trans ux H)
    have H := (pen L (by omega) f.1 ⟨C.1,rx,C.2.2.1,d⟩ v B.2.1).2
    exact L.sys.irr (L.sys.trans xv H)

end Bridge.Clean.Time.Nest.Scale.Iter
