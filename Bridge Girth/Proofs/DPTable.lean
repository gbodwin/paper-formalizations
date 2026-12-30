import DPOwner
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}
variable {f : V × V → V × V} {vs : List V}
def Owned (C : Costs V) (H D : List (V × V)) (f : V × V → V × V) :=
  ∀ e∈H, f e∈D ∧ Need C H (f e) e

def Within (H : List (V × V)) (vs : List V) :=
  ∀ e∈H, e.1∈vs ∧ e.2∈vs

def table (H D : List (V × V)) (f : V × V → V × V) : Rows (V × V) V :=
  H.map (fun e => (f e,e.1)) ++ D.map (fun d => (d,d.2))

def before (C : Costs V) (H D : List (V × V)) (f : V × V → V × V) : Edge (V × V) V :=
  fun d x y => inc (table H D f) d x ∧ inc (table H D f) d y ∧
    depth C H d.1 x < depth C H d.1 y

theorem member (h : inc (table H D f) d x) :
    (∃ z, (x,z)∈H ∧ f (x,z)=d) ∨ (d∈D ∧ x=d.2) := by
  rcases List.mem_append.mp h with m|m
  · obtain ⟨⟨a,b⟩,i,h⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .inl ⟨b,i,rfl⟩
  obtain ⟨a,i,h⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact .inr ⟨i,rfl⟩

theorem Owned.seen (o : Owned C H D f) (h : inc (table H D f) d x) : Seen C H d x := by
  rcases member h with ⟨z,m,rfl⟩|⟨_,rfl⟩
  · exact .inr ⟨_,(o _ m).2⟩
  exact .inl rfl

theorem Owned.out (o : Owned C H D f) (h : before C H D f d x y) :
    ∃ z, Need C H d (x,z) ∧ f (x,z)=d := by
  rcases member h.1 with ⟨z,m,rfl⟩|⟨_,rfl⟩
  · exact ⟨_,(o _ m).2,rfl⟩
  have lt := h.2.2
  rcases o.seen h.2.1 with rfl|⟨_,n⟩
  · exact False.elim (Nat.lt_irrefl _ lt)
  exact False.elim (Nat.lt_asymm lt n.terminal)

theorem Owned.unique (o : Owned C H D f) (h : before C H D f d x y)
    (g : before C H D f q x y) : d=q := by
  obtain ⟨z,i,rfl⟩ := o.out h
  obtain ⟨a,j,rfl⟩ := o.out g
  have u := sameHead i (o.seen h.2.1) h.2.2 j (o.seen g.2.1) g.2.2
  rw [u]

theorem Owned.free (o : Owned C H D f) (A : V × V → V × V → Prop) :
    Free (before C H D f) A 2 := by
  intro r m v e size wit
  have pos := wit.pos
  have mm : m=1 := by omega
  subst m
  exact wit.diff 0 (by omega) (o.unique (wit.step 0 (by omega)) wit.river)

end Bridge.Clean.Distance
