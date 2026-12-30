import PairMoment
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {k : Nat} {q a t r : P} {x y z u v : V}

theorem walk4 (L : Law E A s k) (hk : 4 ≤ k)
    (qr : A q r) (tr : A t r) (ar : A a r) (qt : q ≠ t) (qa : q ≠ a) (ta : t ≠ a)
    (e : E q x y) (f : E t y z) (g : E a z u) (river : E r x u) : False := by
  let w := fun i : Nat => if i=0 then x else if i=1 then y else if i=2 then z else u
  let l := fun i : Nat => if i=0 then q else if i=1 then t else a
  apply L.path (m := 3) (r := r) (v := w) (e := l) _ hk
  · intro i j lt b
    unfold l; repeat' first | assumption | omega | split
  refine ⟨by decide,river,?_,?_,?_⟩
  · intro i b
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact e
    · exact f
    exact g
  · intro i _; unfold l; repeat' first | assumption | split
  intro i _; unfold l
  repeat' first | exact distinct L qr | exact distinct L tr | exact distinct L ar | split

/-- At the second pivot a the common row q is earlier than a.
Use only q,t and a,t precedence. -/
theorem otherPivot (L : Law E A s k) (hk : 3 ≤ k)
    (qa : A q a) (at' : A a t) (m : joint s q a x) (n : joint s q a y)
    (tx : joint s a t x) (B : bracket s E a t x u v) : E a u y ∧ E a y v := by
  obtain ⟨l,r,b,c⟩ := B
  have qt := L.ord.trans _ _ _ qa at'
  have xa : ∀ {w z}, joint s q a w → joint s q a z → E a w z → E q z w := by
    intro w z i j e
    have ne : w ≠ z := fun p => L.sys.irr (p ▸ e : E a z z)
    exact (L.sys.total i.1 j.1 ne).resolve_left (fun h => distinct L qa (L.own h e))
  have tu := back L at' l tx b
  have tv := back L at' tx r c
  constructor
  · have ne : u ≠ y := by
      intro e; subst u; exact distinct L qt (L.own (xa n m b) tu)
    apply (L.sys.total l.1 n.2 ne).resolve_right
    intro bad
    exact triangle L hk qt at' (distinct L qa) (xa n m (L.sys.trans bad b)) bad tu
  have ne : y ≠ v := by
    intro e; subst v; exact distinct L qt (L.own (xa m n c) tv)
  apply (L.sys.total n.2 r.1 ne).resolve_right
  intro bad
  exact triangle L hk at' qt (distinct L qa).symm bad (xa m n (L.sys.trans c bad)) tv

def wings (s : Rows P V) (E : Edge P V) (a t : P) (x : V) :=
  ∃ u v, bracket s E a t x u v

theorem across (L : Law E A s k) (hk : 4 ≤ k)
    (qa : A q a) (at' : A a t) (tr : A t r)
    (m : joint s q a x) (n : joint s q a y)
    (tx : joint s q t x) (ry : joint s q r y)
    (wing : wings s E a t x) (B : bracket s E q r y u v)
    (tz : joint s q t z) : E q u z ∧ E q z v := by
  have low : 3 ≤ k := by omega
  have qt := L.ord.trans _ _ _ qa at'
  have ar := L.ord.trans _ _ _ at' tr
  have qr := L.ord.trans _ _ _ qt tr
  obtain ⟨l,g,F⟩ := wing
  have ax : joint s a t x := ⟨m.2,tx.2⟩
  obtain ⟨ly,yg⟩ := otherPivot L low qa at' m n ax F
  have xl := back L at' F.1 ax F.2.2.1
  have gx := back L at' ax F.2.1 F.2.2.2
  obtain ⟨ux,xv⟩ := enclose L low qa ar n ry B m
  obtain ⟨lu,rv,uy,yv⟩ := B
  have yu := back L qr lu ry uy
  have vy := back L qr ry rv yv
  constructor
  · have bad : z=u ∨ E q z u → False := by
      intro fail
      have zx : E q z x := fail.elim (fun e => e.symm ▸ ux) (fun f => L.sys.trans f ux)
      have gz := L.sys.trans gx (back L qt tz tx zx)
      rcases fail with eq|e
      · subst z
        exact triangle L low ar tr (distinct L at') yg gz yu
      exact walk4 L hk ar tr qr (distinct L at') (distinct L qa).symm (distinct L qt).symm yg gz e yu
    exact (L.sys.total lu.1 tz.1 (fun e => bad (.inl e.symm))).resolve_right
      (fun e => bad (.inr e))
  have bad : v=z ∨ E q v z → False := by
    intro fail
    have xz : E q x z := fail.elim (fun e => e ▸ xv) (fun f => L.sys.trans xv f)
    have zl := L.sys.trans (back L qt tx tz xz) xl
    rcases fail with eq|e
    · subst z
      exact triangle L low tr ar (distinct L at').symm zl ly vy
    exact walk4 L hk qr tr ar (distinct L qt) (distinct L qa) (distinct L at').symm e zl ly vy
  exact (L.sys.total tz.1 rv.1 (fun e => bad (.inl e.symm))).resolve_right
    (fun e => bad (.inr e))
end Bridge.Clean.Time.Nest
