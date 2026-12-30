import GapGate
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l : List P}

variable {i j : Time.Nest.Hit P V} {rank : V → Nat}

def bright (F : Levels s E A b h) (f : P → Nat) (i : Time.Nest.Hit P V) :=
  active F f i.1.1 i.2.1 i.1.2

noncomputable def lit (F : Levels s E A b h) (f : P → Nat) :=
  select (meets s A) (bright F f)

def stable (s : Rows P V) (E : Edge P V) (A : P → P → Prop) (vs : List V)
    (f : P → Nat) (rank : V → Nat) (i : Time.Nest.Hit P V) :=
  persists s E A vs f rank i.1.1 i.2.1 i.1.2

theorem hitsND (nd : s.Nodup) (A : P → P → Prop) : (meets s A).Nodup :=
  sub.nodup (sub.nodup (sqND nd))

theorem kept (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (F : Levels s E A b h) (f : P → Nat) (inj : Distinguish vs rank) :
    count (lit F f) (stable s E A vs f rank) ≤ ps.length*ps.length := by
  rw [← sqLength]
  apply cardMap (f:=label) (sub.nodup (sub.nodup (hitsND D.nd A)))
  · intro i m
    have a := touched (sel.mp (sel.mp m).1).2
    exact inSquare.mpr ⟨D.row (_,_) a.1,D.row (i.2.1,i.1.2) a.2⟩
  rintro ⟨⟨q,x⟩,⟨r,w⟩⟩ m ⟨⟨q',y⟩,⟨r',z⟩⟩ n eq
  obtain ⟨e,h⟩ := Prod.mk.inj eq
  change q=q' at e; change r=r' at h; subst q'; subst r'
  obtain ⟨u,i⟩ := sel.mp m
  obtain ⟨v,j⟩ := sel.mp n
  exact hitEq (sel.mp u).1 (sel.mp v).1 rfl
    (unique D o free inj (sel.mp u).2 (sel.mp v).2 i j)

def due (F : Levels s E A b h) (f : P → Nat) (vs : List V) (rank : V → Nat)
    (i : Time.Nest.Hit P V) (z : P × V) :=
  i ∈ lit F f ∧ ¬stable s E A vs f rank i ∧ i.1.1=z.1 ∧
    First (channel s E z.1 f) (old A i.2.1) (pts s vs z.1) rank i.1.2 z.2

theorem debit (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (F : Levels s E A b h) (f : P → Nat) (rank : V → Nat) :
    count (lit F f) (fun i => ¬stable s E A vs f rank i) ≤ s.length := by
  apply Iter.byChoice (due F f vs rank) (sub.nodup (sub.nodup (hitsND D.nd A)))
  · intro i m
    obtain ⟨u,g⟩ := sel.mp m
    have a := (touched (sel.mp u).2).1
    have y : i.1.2 ∈ pts s vs i.1.1 := sel.mpr ⟨D.col (_,_) a,a⟩
    obtain ⟨w,h⟩ := firstOld (channel s E i.1.1 f) (old A i.2.1) rank y
    exact ⟨(_,w),(sel.mp h.1).2,u,g,rfl,h⟩
  rintro ⟨⟨q,x⟩,⟨r,w⟩⟩ ⟨⟨q',y⟩,⟨r',z⟩⟩ ⟨a,b⟩ ⟨u,g,e,m⟩ ⟨v,h,l,n⟩
  change q=a at e; change q'=a at l; subst q; subst q'
  by_cases eq : r=r'
  · subst r'
    exact hitEq (sel.mp u).1 (sel.mp v).1 rfl (singleOld D o free
      (touched (sel.mp u).2).2 (touched (sel.mp v).2).2 (m.2.1.trans n.2.1.symm))
  rcases o.total _ _ eq with p|p
  · exact False.elim (once o p g m n)
  exact False.elim (once o p h n m)

theorem ledger (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (F : Levels s E A b h) (f : P → Nat) :
    (lit F f).length ≤ ps.length*ps.length+s.length := by
  obtain ⟨rank,inj⟩ := ranking vs
  rw [← part _ (stable s E A vs f rank)]
  exact Nat.add_le_add (kept D o free F f inj) (debit D o free F f rank)

end Bridge.Clean.Hop.Gap
