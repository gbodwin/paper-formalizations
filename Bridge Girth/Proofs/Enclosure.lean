import Endpoints
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {k : Nat} {q a t : P} {x y z : V}

def joint (s : Rows P V) (q a : P) (x : V) := inc s q x ∧ inc s a x

theorem distinct (L : Law E A s k) (o : A q a) : q ≠ a :=
  fun h => L.ord.irr a (h ▸ o)

theorem back (L : Law E A s k) (o : A q a)
    (h : joint s q a x) (g : joint s q a y) (e : E q x y) : E a y x := by
  have ne : x ≠ y := by intro b; subst y; exact L.sys.irr e
  exact (L.sys.total h.2 g.2 ne).resolve_left (fun w => distinct L o (L.own e w))

theorem triangle (L : Law E A s k) (hk : 3 ≤ k)
    (qt : A q t) (at' : A a t) (qa : q ≠ a)
    (u : E q x y) (v : E a y z) (w : E t x z) : False := by
  let f := fun i : Nat => if i=0 then x else if i=1 then y else z
  let g := fun i : Nat => if i=0 then q else a
  apply L.path (m := 2) (r := t) (v := f) (e := g) _ hk
  · intro i j lt b; rw [show i=0 by omega,show j=1 by omega]; exact qa
  refine ⟨by decide,w,?_,?_,?_⟩
  · intro i b
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact u
    exact v
  · intro i _; unfold g; split <;> assumption
  intro i _; unfold g; split
  · exact distinct L qt
  exact distinct L at'

/-- Any two earlier common points on the same side of x are
strictly closer than the later partner's points on that side. -/
theorem left (L : Law E A s k) (hk : 3 ≤ k) (qa : A q a) (at' : A a t)
    (a0 : joint s q a x) (a1 : joint s q a y)
    (t0 : joint s q t x) (t1 : joint s q t z)
    (u : E q y x) (v : E q z x) : E q z y := by
  have qt := L.ord.trans _ _ _ qa at'
  have ax := back L qa a1 a0 u
  have tx := back L qt t1 t0 v
  have ne : z ≠ y := by
    intro h; subst z; exact distinct L at' (L.own ax tx)
  exact (L.sys.total t1.1 a1.1 ne).resolve_right
    (fun bad => triangle L hk at' qt (distinct L qa).symm ax bad tx)

theorem right (L : Law E A s k) (hk : 3 ≤ k) (qa : A q a) (at' : A a t)
    (a0 : joint s q a x) (a1 : joint s q a y)
    (t0 : joint s q t x) (t1 : joint s q t z)
    (u : E q x y) (v : E q x z) : E q y z := by
  have qt := L.ord.trans _ _ _ qa at'
  have ax := back L qa a0 a1 u
  have tx := back L qt t0 t1 v
  have ne : y ≠ z := by
    intro h; subst z; exact distinct L at' (L.own ax tx)
  exact (L.sys.total a1.1 t1.1 ne).resolve_right
    (fun bad => triangle L hk qt at' (distinct L qa) bad ax tx)

def inside (s : Rows P V) (E : Edge P V) (q a t : P) :=
  ∃ u v, joint s q t u ∧ joint s q t v ∧
    ∀ y, joint s q a y → E q u y ∧ E q y v

def bracket (s : Rows P V) (E : Edge P V) (q t : P) (x u v : V) :=
  joint s q t u ∧ joint s q t v ∧ E q u x ∧ E q x v

theorem enclose (L : Law E A s k) (hk : 3 ≤ k) (qa : A q a) (at' : A a t)
    (a0 : joint s q a x) (t0 : joint s q t x) {u v : V} (B : bracket s E q t x u v)
    (h : joint s q a y) : E q u y ∧ E q y v := by
  obtain ⟨l,r,b,c⟩ := B
  by_cases e : y=x
  · subst y; exact ⟨b,c⟩
  rcases L.sys.total h.1 a0.1 e with z|z
  · exact ⟨left L hk qa at' a0 h t0 l z b,L.sys.trans z c⟩
  exact ⟨L.sys.trans b z,right L hk qa at' a0 h t0 r z c⟩

end Bridge.Clean.Time.Nest
