import MatchingGap
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}

structure Board (E : Edge P V) (s : Rows P V) (ps : List P) (vs : List V) : Prop where
  data : Data E s ps vs
  lin : Linear E
  free : Free E All 4

theorem Board.joint (D : Board E s ps vs) (ne : a≠b) (ax : inc s a x) (ay : inc s a y)
    (bx : inc s b x) (by' : inc s b y) : x=y := by
  apply Classical.byContradiction
  intro h
  have eq := fun {x y : V} (i : E a x y) (j : E b x y) =>
    ne (owner D.data (o:=false) rfl D.free (by decide) i j)
  rcases D.data.sys.total ax ay h with i|i <;> rcases D.data.sys.total bx by' h with j|j
  · exact eq i j
  · exact D.lin i j
  · exact D.lin i j
  · exact eq i j

theorem Board.generator (D : Board E s ps vs) (ab : a≠b) (qb : q≠b)
    (i : inc s b x) (j : inc s b y) (u : E a x z) (v : E q y z) : a=q := by
  apply Classical.byContradiction
  intro ne
  by_cases eq : x=y
  · subst y; exact ne (owner D.data (o:=false) rfl D.free (by decide) u v)
  rcases D.data.sys.total i j eq with l|l
  · exact Fan.noTri D.data.sys D.free (by decide) qb.symm ab.symm (Ne.symm ne) l v u
  exact Fan.noTri D.data.sys D.free (by decide) ab.symm qb.symm ne l u v

structure Hit (s : Rows P V) (E : Edge P V) (a b r : P) (x y : V) : Prop where
  left : inc s a x
  right : inc s b y
  leftOther : r≠a
  rightOther : r≠b
  forward : E r x y

theorem Board.cross (D : Board E s ps vs) (p : Hit s E a b r x y)
    (w : Hit s E a b t u v) (f : E a x u) (g : E b v y) : False := by
  have rt : t≠r := by
    rintro rfl
    have h := D.data.sys.support p.forward
    have i := D.data.sys.support w.forward
    have eq := D.joint p.leftOther h.1 i.1 p.left w.left
    exact D.data.sys.irr (eq ▸ f)
  let l := fun i : Nat => if i=0 then x else if i=1 then u else if i=2 then v else y
  let e := fun i : Nat => if i=0 then a else if i=1 then t else b
  apply noBypassOfGap D.data.sys.orders D.free D.lin.gap D.lin (by decide) 3 (by decide)
  refine ⟨r,l,e,by decide,p.forward,?_,fun _ _ => trivial,?_⟩
  · intro i j
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact f
    · exact w.forward
    exact g
  intro i _
  unfold e
  repeat' first | exact p.leftOther.symm | exact rt | exact p.rightOther.symm | split
end Bridge.Clean.Sampling
