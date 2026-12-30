import DPBest
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

/-- An indispensable edge on minimum-hop shortest paths. -/
def Need (C : Costs V) (G : List (V × V)) (d e : V × V) :=
  (∃ l, Best C G d.1 d.2 l) ∧ ∀ l, Best C G d.1 d.2 l → e∈l

def Seen (C : Costs V) (G : List (V × V)) (d : V × V) (x : V) :=
  x=d.2 ∨ ∃ y, Need C G d (x,y)

theorem cutAt (o : Seen C G d x) (h : Best C G d.1 d.2 l) :
    ∃ u v, l=u++v ∧ Path G d.1 x u ∧ Path G x d.2 v ∧
      depth C G d.1 x=u.length := by
  rcases o with rfl|⟨y,a⟩
  · exact ⟨_,[],(List.append_nil l).symm,h.1.1,.nil _,h.depthEq⟩
  obtain ⟨u,v,rfl,p,m⟩ := h.1.1.fromEdge (a.2 _ h)
  exact ⟨_,_,rfl,p,m,(h.first p m).depthEq⟩

theorem Need.head (o : Need C G d (x,y)) (h : Best C G d.1 d.2 (l++u))
    (a : Path G d.1 x l) (b : Path G x d.2 u) : ∃ v, u=(x,y)::v := by
  obtain ⟨p,v,e,i,j⟩ := h.1.1.fromEdge (o.2 _ h)
  have g : Best C G d.1 d.2 (p++(x,y)::v) := e ▸ h
  exact ⟨_,(samePlace e ((h.first a b).sameLen (g.first i j))).2⟩

theorem Need.terminal (o : Need C G d (x,y)) : depth C G d.1 x < depth C G d.1 d.2 := by
  obtain ⟨l,h⟩ := o.1
  obtain ⟨u,v,rfl,i,j⟩ := h.1.1.fromEdge (o.2 _ h)
  rw [(h.first i j).depthEq,h.depthEq,List.length_append,List.length_cons]
  omega

theorem Need.one (o : Need C G d (x,y)) (b : Need C G d (x,z)) : y=z := by
  obtain ⟨l,h⟩ := o.1
  obtain ⟨u,v,rfl,i,j⟩ := h.1.1.fromEdge (o.2 _ h)
  obtain ⟨w,e⟩ := b.head h i j
  exact (Prod.mk.inj (List.cons.inj e).1).2

theorem depthInj (a : Seen C G d x) (b : Seen C G d y)
    (eq : depth C G d.1 x=depth C G d.1 y) : x=y := by
  by_cases e : ∃ l, Best C G d.1 d.2 l
  · obtain ⟨l,h⟩ := e
    obtain ⟨u,v,r,i,_,p⟩ := cutAt a h
    obtain ⟨w,t,s,j,_,q⟩ := cutAt b h
    have f := (samePlace (r.symm.trans s) (by omega)).1
    subst w;exact i.dest j
  have endpt : ∀ ⦃x⦄, Seen C G d x → x=d.2 := fun _ j =>
    j.resolve_right (fun ⟨_,p⟩ => e p.1)
  exact (endpt a).trans (endpt b).symm

theorem Need.sectionPath (o : Need C G d (x,z)) (b : Seen C G d y)
    (lt : depth C G d.1 x<depth C G d.1 y) :
    ∃ u m v, Best C G d.1 d.2 (u++m++v) ∧ Path G d.1 x u ∧
      Best C G x y m ∧ Path G y d.2 v ∧ m≠[] := by
  obtain ⟨l,h⟩ := o.1
  obtain ⟨u,v,r,i,_,p⟩ := cutAt (.inr ⟨z,o⟩) h
  obtain ⟨w,t,s,j,k,q⟩ := cutAt b h
  rcases List.append_eq_append_iff.mp (r.symm.trans s) with ⟨m,rfl,_⟩|⟨m,rfl,_⟩
  · have u' : Best C G d.1 d.2 (u++m++t) := s ▸ h
    obtain ⟨a,aa,g⟩ := j.split
    have := i.dest aa
    subst a
    refine ⟨u,m,t,u',i,u'.middle i g k,k,?_⟩
    rw [List.length_append] at q
    intro e;subst m;simp at q;omega
  rw [List.length_append] at p;omega

theorem sameHead (o : Need C G d (x,z)) (b : Seen C G d y)
    (lt : depth C G d.1 x<depth C G d.1 y)
    (o' : Need C G q (x,a)) (b' : Seen C G q y)
    (lt' : depth C G q.1 x<depth C G q.1 y) : z=a := by
  obtain ⟨u,m,v,h,i,j,k,_⟩ := o.sectionPath b lt
  obtain ⟨u',m',v',h',i',j',k',ne⟩ := o'.sectionPath b' lt'
  have g := h.swap i j.1.1 k j'
  rw [List.append_assoc] at g h'
  obtain ⟨_,p⟩ := o.head g i (j'.1.1.join k)
  obtain ⟨_,r⟩ := o'.head h' i' (j'.1.1.join k')
  cases m' with
  | nil => contradiction
  | cons e l =>
    exact (Prod.mk.inj ((List.cons.inj p).1.symm.trans (List.cons.inj r).1)).2

end Bridge.Clean.Distance
