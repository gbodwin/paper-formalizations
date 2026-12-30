import Packets
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {P V : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V} {k : Nat}

structure Plane (E : Edge P V) (s : Rows P V) : Prop where
  sys : System E (inc s)
  lin : Linear E
  own : ∀ {a b x y}, E a x y → E b x y → a = b
  free : Free E All 5

theorem plane (d : Data E s ps vs) (f : Free E All k) (hk : 5 ≤ k) (lin : Linear E) :
    Plane E s :=
  ⟨d.sys,lin,fun x y => owner d (o := false) rfl f (by omega) x y,
    fun _ _ _ _ le => f (Nat.le_trans le hk)⟩

variable {a b c r t : P} {x y z u w : V}

theorem Plane.meet (h : Plane E s) (ne : a ≠ b)
    (ax : inc s a x) (bx : inc s b x) (ay : inc s a y) (by' : inc s b y) : x=y := by
  by_cases e : x=y
  · exact e
  exfalso
  rcases h.sys.total ax ay e with p|p <;> rcases h.sys.total bx by' e with q|q
  · exact ne (h.own p q)
  · exact h.lin p q
  · exact h.lin q p
  exact ne (h.own p q)

theorem Plane.diff (h : Plane E s) (e : E a x y) : x ≠ y := by
  rintro rfl; exact h.sys.irr e

theorem Plane.tri (h : Plane E s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (l : E a x y) (m : E b y z) (e : E c x z) : False := by
  let v := fun i : Nat => if i=0 then x else if i=1 then y else z
  let f := fun i : Nat => if i=0 then a else b
  refine h.free (r := c) (m := 2) (v := v) (e := f) (by decide)
    ⟨⟨by decide,e,?_,fun _ _ => trivial,?_⟩,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact l
    exact m
  · intro i _; unfold f; split <;> assumption
  · intro i j lt le
    unfold v
    repeat' first | omega | exact h.diff l | exact h.diff e | exact h.diff m | split
  intro i j lt le
  rw [show i=0 by omega,show j=1 by omega]; exact ab

theorem Plane.cycle (h : Plane E s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ax : inc s a x) (by' : inc s b y) (au : inc s a u) (bu : inc s b u)
    (xy : E c x y) (nx : x ≠ u) (ny : y ≠ u) : E a u x ∧ E b y u := by
  rcases h.sys.total ax au nx with g|g <;> rcases h.sys.total by' bu ny with l|l
  · exact False.elim (h.tri bc.symm ac.symm ab.symm xy l g)
  · exact False.elim (h.tri ab ac bc g l xy)
  · exact ⟨g,l⟩
  exact False.elim (h.tri ac ab bc.symm g xy l)

/-- River a, four steps with labels b,r,c,t. Opposite arcs are excluded. -/
theorem Plane.five (h : Plane E s)
    (ab : a ≠ b) (ar : a ≠ r) (ac : a ≠ c) (at' : a ≠ t)
    (br : b ≠ r) (bc : b ≠ c) (bt : b ≠ t) (rc : r ≠ c) (rt : r ≠ t) (ct : c ≠ t)
    (river : E a u w) (one : E b u z) (two : E r z x) (three : E c x y)
    (four : E t y w) : False := by
  have ux : u ≠ x := by rintro rfl; exact h.lin one two
  have uy : u ≠ y := by rintro rfl; exact at' (h.own river four)
  have zy : z ≠ y := by rintro rfl; exact h.lin two three
  have zw : z ≠ w := by rintro rfl; exact ab (h.own river one)
  have xw : x ≠ w := by rintro rfl; exact h.lin three four
  let v : Nat → V := fun i => if i=0 then u else if i=1 then z else if i=2 then x else
    if i=3 then y else w
  let f : Nat → P := fun i => if i=0 then b else if i=1 then r else if i=2 then c else t
  refine h.free (r := a) (m := 4) (v := v) (e := f) (by decide)
    ⟨⟨by decide,river,?_,fun _ _ => trivial,?_⟩,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · exact one
    · exact two
    · exact three
    exact four
  · intro i _; unfold f
    repeat' first | exact Ne.symm ab | exact Ne.symm ar | exact Ne.symm ac | exact Ne.symm at' | split
  · intro i j lt le
    have h01 := h.diff one
    have h12 := h.diff two
    have h23 := h.diff three
    have h34 := h.diff four
    have h04 := h.diff river
    unfold v
    repeat' first | assumption | omega | split
  intro i j lt le
  unfold f
  repeat' first | assumption | omega | split
end Bridge.Clean.Fan
