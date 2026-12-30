import GapPaint
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l : List P}

theorem closed (D : Data E s ps vs) (L : Time.Law E A s k)
    (F : Levels s E A b h) :
    count (select (meets s A) (middle F)) (fun i => ¬openHit F i) ≤ s.length := by
  apply cardMap (f:=fun i => (i.2.1,i.1.2)) (sub.nodup (sub.nodup (hitsND D.nd A)))
  · intro i m
    exact (info (sel.mp (sel.mp m).1).1).2.1.2
  rintro ⟨⟨q,x⟩,⟨t,w⟩⟩ m ⟨⟨a,y⟩,⟨r,z⟩⟩ n eq
  obtain ⟨e,h⟩ := Prod.mk.inj eq
  change t=r at e; change x=y at h; subst r; subst y
  obtain ⟨u,ng⟩ := sel.mp m
  obtain ⟨v,nh⟩ := sel.mp n
  obtain ⟨i,g⟩ := sel.mp u
  obtain ⟨j,h⟩ := sel.mp v
  have qx : Six.eligible F x t q := ⟨(info i).1,(info i).2.1,g⟩
  have ax : Six.eligible F x t a := ⟨(info j).1,(info j).2.1,h⟩
  by_cases ne : q=a
  · subst a; exact hitEq i j rfl rfl
  rcases Nat.le_total (lead s E t a) (lead s E t q) with l|l
  · exact False.elim (ng ⟨a,qualify L D qx ax ne l⟩)
  exact False.elim (nh ⟨q,qualify L D ax qx (Ne.symm ne) l⟩)

theorem charges (D : Data E s ps vs) (o : Strict A) (free : ∀ j, Free E A j)
    (F : Levels s E A 2 h) :
    (meets s A).length ≤ 5*s.length+8*(ps.length*ps.length) := by
  have L := Time.law D o (free 3) (by decide)
  have a := Nat.le_trans (mono (sub (s:=meets s A) (P:=middle F))) (mean D o free F)
  have m := Nat.add_le_add a (closed D L F)
  rw [part] at m
  have n := Nat.add_le_add m (Time.Nest.cost F L D)
  change count (meets s A) (middle F) + _ ≤ _ at n
  rw [part] at n
  omega
end Bridge.Clean.Hop.Gap
