import LongWing
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Six
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}

def eligible (F : Levels s E A b h) (x : V) (t a : P) :=
  A a t ∧ joint s a t x ∧ core F a t x

def first (s : Rows P V) (E : Edge P V) (a t : P) (z : V) :=
  joint s a t z ∧ ∀ y, joint s a t y → place s E t z ≤ place s E t y

theorem earliest (D : Data E s ps vs) (m : joint s a t x) :
    ∃ z, first s E a t z := by
  have n : select vs (joint s a t) ≠ [] := by
    have p : x ∈ select vs (joint s a t) := sel.mpr ⟨D.col (t,x) m.2,m⟩
    intro f; rw [f] at p; contradiction
  obtain ⟨z,mz,_,_,h⟩ := ends _ (place s E t) n
  exact ⟨z,(sel.mp mz).2,fun y g => (h y (sel.mpr ⟨D.col (t,y) g.2,g⟩)).1⟩

open scoped Classical
noncomputable def lead (s : Rows P V) (E : Edge P V) (t a : P) :=
  if h : ∃ z, first s E a t z then place s E t (Classical.choose h) else 0

theorem spec (D : Data E s ps vs) (m : joint s a t x) :
    ∃ z, first s E a t z ∧ lead s E t a = place s E t z := by
  have h := earliest D m
  exact ⟨_,Classical.choose_spec h,by simp [lead,h]⟩

theorem qualify (L : Law E A s k) (D : Data E s ps vs)
    (u : eligible F x t q) (v : eligible F x t a) (ne : q ≠ a)
    (le : lead s E t a ≤ lead s E t q) : Wide F x q a t := by
  refine ⟨u.1,v.1,ne,⟨u.2.1.1,v.2.1.1⟩,u.2.1,u.2.2,v.2.2,?_⟩
  obtain ⟨z,⟨az,f⟩,l⟩ := spec D v.2.1
  obtain ⟨w,⟨_,g⟩,r⟩ := spec D u.2.1
  rw [l,r] at le
  obtain ⟨_,p,C,_⟩ := v.2.2
  have d := Nest.advance D (back L v.1 v.2.1 C.2.1 C.2.2.2)
  have zx : z ≠ x := fun e => Nat.not_le_of_gt d (e ▸ f _ C.2.1)
  refine ⟨z,az,?_⟩
  intro y my
  have zy : z ≠ y := by
    intro e; subst y
    exact zx (L.third (u := (q,a)) ⟨ne,my.1,az.1⟩
      ⟨ne,u.2.1.1,v.2.1.1⟩ (fun h => h.elim (distinct L u.1) (distinct L v.1)) az.2 u.2.1.2)
  exact (L.sys.total az.2 my.2 zy).resolve_right fun e =>
    Nat.not_le_of_gt (Nest.advance D e) (Nat.le_trans le (g _ my))

theorem poor (L : Law E A s k) (D : Data E s ps vs) {U : List P}
    (nd : U.Nodup) (sub : U ⊆ ps) (ok : ∀ q ∈ U, eligible F x t q)
    (few : ∀ q ∈ U, count ps (fun a => Wide F x q a t) < d) : U.length ≤ d := by
  by_cases z : U=[]
  · simp [z]
  obtain ⟨_,_,q,mq,high⟩ := ends U (lead s E t) z
  have pay := oneCost nd sub (fun a => Wide F x q a t) (fun a => q=a)
    (fun a ma ne => qualify L D (ok q mq) (ok a ma) ne (high a ma).2)
  have one : count ps (fun a => q=a) ≤ 1 :=
    Iter.single (Clean.sub.nodup D.labels)
      (fun _ u _ v => (sel.mp u).2.symm.trans (sel.mp v).2)
  have := few _ mq
  omega

end Bridge.Clean.Time.Nest.Scale.Six
