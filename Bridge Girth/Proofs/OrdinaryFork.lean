import StrongCycle
set_option autoImplicit false
namespace Bridge.Clean.Strong.Compare
open Dye Time.Nest
variable {P V X Y Z : Type} {s t : Rows P V} {E : Edge P V} {ps : List P} {vs : List V}
  {k n p T L D : Nat} {a q r : P} {x y z : V}

/-- A main row a, a second row q through x, and another point z on q. -/
def Fork (s : Rows P V) (a q : P) (x z : V) :=
  inc s a x ∧ inc s q x ∧ inc s q z ∧ a ≠ q ∧ x ≠ z

theorem noSharedPair (d : Data E s ps vs) (free : Free E All k) (hk : 3≤k)
    (lin : Linear E) (ax : inc s a x) (ay : inc s a y)
    (qx : inc s q x) (qy : inc s q y) (ne : a ≠ q) : x=y := by
  apply Classical.byContradiction
  intro h
  rcases d.sys.total ax ay h with e|e <;> rcases d.sys.total qx qy h with f|f
  · exact ne (owner d (o:=false) rfl free (by omega) e f)
  · exact lin e f
  · exact lin f e
  exact ne (owner d (o:=false) rfl free (by omega) e f)

theorem noDouble (d : Data E s ps vs) (free : Free E All k) (hk : 3≤k)
    (lin : Linear E) (f : Fork s a q x z) (g : Fork s a r y z)
    (same : E q x z ↔ E r y z) (step : E a x y) : False := by
  obtain ⟨ax,qx,qz,aq,xz⟩ := f
  obtain ⟨ay,ry,rz,ar,yz⟩ := g
  have qr : q≠r := by
    rintro rfl
    have h := noSharedPair d free hk lin ax ay qx ry aq
    subst y
    exact d.sys.irr step
  by_cases e : E q x z
  · exact Fan.noTri d.sys free hk ar aq qr.symm step (same.mp e) e
  have b := (d.sys.total qx qz xz).resolve_left e
  have c := (d.sys.total ry rz yz).resolve_left (mt same.mpr e)
  exact Fan.noTri d.sys free hk aq.symm qr ar b step c

theorem forkUnique (d : Data E s ps vs) (free : Free E All k) (hk : 3≤k)
    (lin : Linear E) (f : Fork s a q x z) (g : Fork s a r y z)
    (same : E q x z ↔ E r y z) : x=y ∧ q=r := by
  have xy : x=y := by
    apply Classical.byContradiction
    intro h
    exact (d.sys.total f.1 g.1 h).elim (noDouble d free hk lin f g same)
      (noDouble d free hk lin g f same.symm)
  subst y
  refine ⟨rfl,?_⟩
  obtain ⟨_,qx,qz,_,xz⟩ := f
  obtain ⟨_,rx,rz,_,_⟩ := g
  by_cases e : E q x z
  · exact owner d (o:=false) rfl free (by omega) e (same.mp e)
  exact owner d (o:=false) rfl free (by omega)
    ((d.sys.total qx qz xz).resolve_left e)
    ((d.sys.total rx rz xz).resolve_left (mt same.mpr e))

theorem others {l : List X} (f : X → Y) (nd : l.Nodup) (x : X) {b : Nat}
    (h : b < mass l f (f x)) :
    b ≤ count l (fun y => f y=f x ∧ y≠x) := by
  let u := select l (fun y => f y=f x)
  have eq : (select u (fun y => y≠x)) = select l (fun y => f y=f x ∧ y≠x) := by
    unfold u select
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases g : f y=f x <;> by_cases i : y=x <;> simp [g,i]
  have ub : count u (fun y => ¬ y≠x) ≤ 1 := by
    apply Nat.le_trans _ (show [x].length≤1 by simp)
    exact List.Sublist.nodup sub (sub.nodup nd) |>.length_le_of_subset
      (fun _ hy => List.mem_singleton.mpr (Classical.byContradiction (sel.mp hy).2))
  have := part u (fun y => y≠x)
  change b < u.length at h
  unfold count at *
  rw [← eq]
  omega

theorem extend (l : List X) (u : List Y) (R : X → Y → Prop) (b : Nat)
    (h : ∀ x ∈ l, b ≤ count u (R x)) :
    l.length*b ≤ count (crossList l u) (fun z => R z.1 z.2) := by
  rw [← Dye.const,← flags,← crossSum l u (fun x y => flag (R x y))]
  exact mon (fun x hx => by rw [flags]; exact h x hx)
end Bridge.Clean.Strong.Compare
