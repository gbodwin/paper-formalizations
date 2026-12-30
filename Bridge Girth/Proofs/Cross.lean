import FanWindow
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V} {a b c r j : P} {u z v x y : V}

theorem Plane.four (d : Plane E s)
    (ab : a ≠ b) (ac : a ≠ c) (ar : a ≠ r) (bc : b ≠ c) (br : b ≠ r) (cr : c ≠ r)
    (river : E a x v) (one : E b x y) (two : E c y u) (three : E r u v) : False := by
  have xu : x ≠ u := by rintro rfl; exact d.lin one two
  have yv : y ≠ v := by rintro rfl; exact d.lin two three
  let l : Nat → V := fun i => if i=0 then x else if i=1 then y else if i=2 then u else v
  let q : Nat → P := fun i => if i=0 then b else if i=1 then c else r
  refine d.free (r := a) (m := 3) (v := l) (e := q) (by decide)
    ⟨⟨by decide,river,?_,fun _ _ => trivial,?_⟩,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact one
    · exact two
    exact three
  · intro i _; unfold q
    repeat' first | exact Ne.symm ab | exact Ne.symm ac | exact Ne.symm ar | split
  · intro i j lt le
    have h01 := d.diff one
    have h12 := d.diff two
    have h23 := d.diff three
    have h03 := d.diff river
    unfold l
    repeat' first | assumption | omega | split
  intro i j lt le
  unfold q
  repeat' first | assumption | omega | split

def wing (E : Edge P V) (t : List X) (w : X → V) (f g h : X → P)
    (c a b : P) (u : V) :=
  point t w f g a b u ∧ ∃ x y, point t w f h a c x ∧ point t w g h b c y ∧
    E c x y ∧ E a u x ∧ E b y u

/-- The other cross edge r-j need not be in the graph. -/
theorem noFork (D : Board s t w f g h) (d : Plane E s)
    (base : wing E t w f g h c a b u)
    (left : wing E t w f g h c a j v)
    (right : wing E t w f g h c r b z)
    (uv : E a u v) (uz : E b u z) : False := by
  obtain ⟨au,x,y,ax,by',_,_,yu⟩ := base
  obtain ⟨av,_,y',_,jy,_,_,yv⟩ := left
  obtain ⟨rz,x',y₀,rx,by₀,xy,zu,_⟩ := right
  have bc := by'.ne D.gh
  have ac := ax.ne D.fh
  have ab := au.ne D.fg
  have bj : b ≠ j := by
    rintro rfl
    exact d.diff uv (d.meet ab (au.use D.left) (au.flip.use D.right)
      (av.use D.left) (av.flip.use D.right))
  have ar : a ≠ r := by
    rintro rfl
    exact d.diff uz (d.meet ab (au.use D.left) (au.flip.use D.right)
      (rz.use D.left) (rz.flip.use D.right))
  have eq := d.meet bc (by'.use D.right) (by'.flip.use D.top)
    (by₀.use D.right) (by₀.flip.use D.top)
  subst y₀
  have yy' : E c y y' := by
    rcases d.sys.total (by'.flip.use D.top) (jy.flip.use D.top)
      (by'.flip.other jy.flip D.top bj) with e|e
    · exact e
    exact False.elim (d.four (jy.ne D.gh) bj.symm (av.ne D.fg).symm bc.symm ac.symm
      ab.symm yv e yu uv)
  have step := d.sys.trans xy yy'
  have rj : r ≠ j := by
    rintro rfl
    exact d.diff step (d.meet (rx.ne D.fh) (rx.use D.left) (rx.flip.use D.top)
      (jy.use D.right) (jy.flip.use D.top))
  exact forbidden D d ar bj au rz rx bc uz zu av rj jy step yv ac uv

end Bridge.Clean.Fan
