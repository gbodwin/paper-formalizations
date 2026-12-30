import TerminalG
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}

structure GirthSix (s : Rows P V) : Prop where
  square : ∀ r u x y, r≠u → x≠y → inc s r x → inc s r y → inc s u x → inc s u y → False
  hex : ∀ r u t x y z, r≠u → r≠t → u≠t → x≠y → x≠z → y≠z →
    inc s r x → inc s r y → inc s u y → inc s u z → inc s t x → inc s t z → False

theorem cycleFree (d : Data E s ps vs) (g : GirthSix s) : Free E All 3 := by
  intro r m x a n w
  have p := w.pos
  have b := d.sys.support w.river
  have c := d.sys.support (w.step 0 p)
  rcases (show m=1 ∨ m=2 by omega) with e|e <;> subst m
  · exact g.square _ _ _ _ (w.diff _ p) (w.nodes 0 1 (by decide) (by decide)) c.1 c.2 b.1 b.2
  have t := d.sys.support (w.step 1 (by decide))
  exact g.hex _ _ _ _ _ _ (w.paths 0 1 (by decide) (by decide)) (w.diff _ p)
    (w.diff 1 (by decide)) (w.nodes 0 1 (by decide) (by decide))
    (w.nodes 0 2 (by decide) (by decide)) (w.nodes 1 2 (by decide) (by decide))
    c.1 c.2 t.1 t.2 b.1 b.2

theorem theorem83 (r : ps.Nodup) (v : vs.Nodup) (e : s.Nodup)
    (row : ∀ z∈s, z.1∈ps) (col : ∀ z∈s, z.2∈vs) (g : GirthSix s) :
    Starting false vs.length ps.length 3 s.length ∧ Starting true vs.length ps.length 3 s.length := by
  obtain ⟨rank,i⟩ := ranking vs
  let E := fun t x y => inc s t x ∧ inc s t y ∧ rank x<rank y
  have d : Data E s ps vs := by
    refine ⟨⟨fun {_ _} h => Nat.lt_irrefl _ h.2.2,
      fun {_ _ _ _} a b => ⟨a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩,
      fun {_ _ _} h => ⟨h.1,h.2.1⟩,?_⟩,e,r,v,row,col⟩
    intro t x y a b n
    have : rank x≠rank y := fun h => n (i x (col _ a) y (col _ b) h)
    exact (Nat.lt_or_gt_of_ne this).imp (fun l => ⟨a,b,l⟩) (fun l => ⟨b,a,l⟩)
  have f : SystemAt false vs.length ps.length 3 s.length :=
    (unchanged (by decide)).mpr ⟨_,_,_,All,_,_,_,rfl,d,cycleFree d g,rfl,rfl,rfl⟩
  exact ⟨FiniteScope.original.mpr f,FiniteScope.original.mpr (inclusion f)⟩
end Bridge.Clean.Budget
