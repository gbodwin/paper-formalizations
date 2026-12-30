import PackYield
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

namespace Lines
abbrev Point := Nat × Nat
variable {w C : Nat} {x y r : Point}

def rect (u v : Nat) := (List.range u).flatMap (fun i => (List.range v).map (Prod.mk i))

theorem rectND (u v : Nat) : (rect u v).Nodup :=
  Box.listND Prod.mk List.nodup_range List.nodup_range (fun _ _ _ _ _ _ => Prod.mk.inj)

theorem rectLen (u v : Nat) : (rect u v).length=u*v := by
  simp [rect,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem inside : x ∈ rect L w ↔ x.1<L ∧ x.2<w := by
  rcases x with ⟨i,j⟩
  simp [rect]

def ground (n L w : Nat) := rect L (2*w) ++ (List.range (n-L*(2*w))).map (Prod.mk L)

theorem groundND (n L w : Nat) : (ground n L w).Nodup := by
  refine List.nodup_append.mpr ⟨rectND _ _,mapDistinct List.nodup_range
    (fun _ _ _ _ e => (Prod.mk.inj e).2),?_⟩
  intro x a y b e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
  subst x
  exact Nat.lt_irrefl _ (inside.mp a).1

def atX (r : Point) (i : Nat) : Point × Point := (r,i,r.2+r.1*i)
def rows (C w L : Nat) := (rect C w).flatMap (fun r => (List.range L).map (atX r))

def move (s : Rows Point Point) : Edge Point Point :=
  fun r x y => inc s r x ∧ inc s r y ∧ x.1 < y.1

theorem info (m : inc (rows C w L) r x) :
    r ∈ rect C w ∧ x.1<L ∧ x.2=r.2+r.1*x.1 := by
  obtain ⟨q,a,b⟩ := List.mem_flatMap.mp m
  obtain ⟨i,k,e⟩ := List.mem_map.mp b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨a,List.mem_range.mp k,rfl⟩

theorem board (fit : C*L ≤ w) (n : Nat) :
    Data (move (rows C w L)) (rows C w L) (rect C w) (ground n L w) := by
  refine ⟨⟨fun h => Nat.lt_irrefl _ h.2.2,fun a b => ⟨a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩,
    fun e => ⟨e.1,e.2.1⟩,?_⟩,Box.listND atX (rectND _ _) List.nodup_range ?_,
    rectND _ _,groundND _ _ _,fun z m => (info (r:=z.1) (x:=z.2) m).1,?_⟩
  · intro r x y m k ne
    rcases Nat.lt_trichotomy x.1 y.1 with l|e|l
    · exact .inl ⟨m,k,l⟩
    · exact False.elim (ne (Prod.ext e (by rw [(info m).2.2,(info k).2.2,e])))
    exact .inr ⟨k,m,l⟩
  · intro a b i j _ _ e
    exact ⟨(Prod.mk.inj e).1,(Prod.mk.inj (Prod.mk.inj e).2).1⟩
  rintro ⟨r,x⟩ m
  obtain ⟨a,b,e⟩ := info (r:=r) (x:=x) m
  obtain ⟨u,v⟩ := inside.mp a
  have c := Nat.mul_le_mul (Nat.le_of_lt u) (Nat.le_of_lt b)
  exact List.mem_append.mpr (.inl (inside.mpr ⟨b,by change x.2<2*w; omega⟩))

end Lines

end Bridge.Clean.Hop.Packing
