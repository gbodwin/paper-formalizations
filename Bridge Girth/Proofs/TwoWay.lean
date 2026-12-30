import Quartets
set_option autoImplicit false
namespace Bridge.Clean.Time
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {ps : List P} {vs : List V} {k : Nat} {u v : Key P} {x y : V} {a : P}

structure Law (E : Edge P V) (A : P → P → Prop) (s : Rows P V) (k : Nat) : Prop where
  sys : System E (inc s)
  ord : Strict A
  own : ∀ {a b x y}, E a x y → E b x y → a=b
  free : Free E A k

theorem law (D : Data E s ps vs) (ord : Strict A) (f : Free E A k) (hk : 2 ≤ k) :
    Law E A s k :=
  ⟨D.sys,ord,fun h q => owner D (o := true) ord f hk h q,f⟩

theorem present.get (m : present s u x) (h : has u a) : inc s a x := by
  rcases h with rfl|rfl
  · exact m.2.1
  exact m.2.2

theorem Law.both (d : Law E A s k) (m : present s u x) (n : present s u y) (ne : x ≠ y) :
    ∃ p, has u p ∧ E p x y := by
  rcases d.sys.total m.2.1 n.2.1 ne with l|l
  · exact ⟨_,.inl rfl,l⟩
  rcases d.sys.total m.2.2 n.2.2 ne with r|r
  · exact ⟨_,.inr rfl,r⟩
  exact False.elim (m.1 (d.own l r))

theorem Law.third (d : Law E A s k) (m : present s u x) (n : present s u y)
    (other : ¬ has u a) (l : inc s a x) (r : inc s a y) : x=y := by
  apply Classical.byContradiction
  intro ne
  apply other
  rcases d.sys.total l r ne with p|p
  · obtain ⟨_,h,e⟩ := d.both m n ne
    exact d.own e p ▸ h
  obtain ⟨_,h,e⟩ := d.both n m (Ne.symm ne)
  exact d.own e p ▸ h

variable {t : List (Tile P V)} {i j : Tile P V}

theorem Family.rigid (b : Family s t) (d : Law E A s k) (mi : i ∈ t) (mj : j ∈ t)
    (ne : i ≠ j) (l : i.l=j.l) : apart i.r j.r := by
  intro p h g
  obtain ⟨x,y,z⟩ := b.ok i mi
  obtain ⟨a,c,_⟩ := b.ok j mj
  exact ne (b.sep i mi j mj (d.third x (l.symm ▸ a) (z.rev p h) (y.get h) (c.get g)) (.inl l))

theorem Family.rigid' (b : Family s t) (d : Law E A s k) (mi : i ∈ t) (mj : j ∈ t)
    (ne : i ≠ j) (r : i.r=j.r) : apart i.l j.l := by
  intro p h g
  obtain ⟨x,y,z⟩ := b.ok i mi
  obtain ⟨a,c,_⟩ := b.ok j mj
  exact ne (b.sep i mi j mj (d.third y (r.symm ▸ c) (z p h) (x.get h) (a.get g)) (.inr r))

theorem Family.simple (b : Family s t) (d : Law E A s k) (mi : i ∈ t) (mj : j ∈ t)
    (l : i.l=j.l) (r : i.r=j.r) : i=j := by
  apply Classical.byContradiction
  intro ne
  exact b.rigid d mi mj ne l i.r.1 (.inl rfl) (.inl (congrArg Prod.fst r.symm))

end Bridge.Clean.Time
