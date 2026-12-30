import DPTable
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}
variable {f : V × V → V × V} {vs : List V}

theorem Owned.nodup (o : Owned C H D f) (h : H.Nodup) (g : D.Nodup) :
    (table H D f).Nodup := by
  refine List.nodup_append.mpr ⟨mapDistinct h ?_,mapDistinct g
    (fun _ _ _ _ e => (Prod.mk.inj e).1),?_⟩
  · rintro ⟨x,y⟩ i ⟨a,b⟩ j eq
    obtain ⟨r,s⟩ := Prod.mk.inj eq
    change x=a at s
    subst a
    have k := (o _ i).2
    rw [r] at k
    exact Prod.ext rfl (k.one (o _ j).2)
  intro z i w j eq
  subst w
  obtain ⟨⟨x,y⟩,a,rfl⟩ := List.mem_map.mp i
  obtain ⟨d,_,e⟩ := List.mem_map.mp j
  obtain ⟨rfl,b⟩ := Prod.mk.inj e
  have lt := (o _ a).2.terminal
  change (f (x,y)).2=x at b
  rw [b] at lt
  exact Nat.lt_irrefl _ lt

theorem Owned.data (o : Owned C H D f) (h : H.Nodup) (g : D.Nodup)
    (v : vs.Nodup) (i : Within H vs) (j : Within D vs) :
    Data (before C H D f) (table H D f) D vs := by
  refine ⟨⟨fun a => Nat.lt_irrefl _ a.2.2,
    fun a b => ⟨a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩,fun a => ⟨a.1,a.2.1⟩,?_⟩,
    o.nodup h g,g,v,?_,?_⟩
  · intro d x y m r ne
    rcases Nat.lt_or_gt_of_ne (fun e => ne (depthInj (o.seen m) (o.seen r) e)) with lt|lt
    · exact .inl ⟨m,r,lt⟩
    exact .inr ⟨r,m,lt⟩
  · rintro ⟨d,x⟩ a
    rcases member a with ⟨_,b,rfl⟩|⟨b,_⟩
    · exact (o _ b).1
    exact b
  rintro ⟨d,x⟩ a
  rcases member a with ⟨_,b,_⟩|⟨b,rfl⟩
  · exact (i _ b).1
  exact (j _ b).2

theorem Owned.size {o : Bool} {A : V × V → V × V → Prop}
    (b : Owned C H D f) (h : H.Nodup) (g : D.Nodup)
    (v : vs.Nodup) (i : Within H vs) (j : Within D vs) (a : Mode o A) :
    Feasible o vs.length D.length 2 (H.length+D.length) :=
  ⟨_,_,_,A,_,_,_,a,b.data h g v i j,b.free A,rfl,rfl,by simp [table]⟩

end Bridge.Clean.Distance
