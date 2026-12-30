import OriginEndpoint
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Hop Hop.Core Distance.Online Offline
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {ps : List P} {vs xs : List V} {n p R T k m : Nat} {r q : P} {x y u v : V}

theorem largeDag (hn : 2≤n) (hp : 0<p) (v : Value n p R) :
    ∃ j T, j≤p ∧ Strong.Compare.OrdinaryDAG n j T ∧ R≤5*(T-j) := by
  by_cases small : R≤5*(n-1)
  · obtain ⟨t,a,b⟩ := base (by omega : 0<n) (by decide : 0<1)
    exact ⟨1,t,hp,a,by omega⟩
  apply Classical.byContradiction
  intro no
  have un : Offline.Uniform n p (R-1) := by
    intro G D j k' l w size
    subst p
    obtain ⟨H,f,t,keep,owns⟩ := Offline.assign G D
    obtain ⟨a,dag,_,b⟩ := Offline.extract owns (t.nodup j) k' (fun z i => l _ (t.subset i)) w
    have lt : 5*(a-D.length)<R :=
      Nat.lt_of_not_ge (fun le => no ⟨_,_,Nat.le_refl _,dag,le⟩)
    exact ⟨H,t,keep,by omega⟩
  have := v.2 _ un
  omega

def Tips (E : Edge P V) (s : Rows P V) (q : P) (x y : V) :=
  inc s q x ∧ inc s q y ∧ ∀ z, inc s q z → (x=z ∨ E q x z) ∧ (z=y ∨ E q z y)

theorem tips (d : Data E s ps vs) (f : Full s ps) (m : r∈ps) :
    ∃ x y, Tips E s r x y := by
  let l := select vs (inc s r)
  obtain ⟨z,i⟩ := f _ m
  have a : z∈l := sel.mpr ⟨d.col _ i,i⟩
  obtain ⟨x,b,y,c,e⟩ := ends l (ix E s r) (List.ne_nil_of_mem a)
  have g := (sel.mp b).2
  have h := (sel.mp c).2
  refine ⟨x,y,g,h,?_⟩
  intro w u
  obtain ⟨lo,hi⟩ := e w (sel.mpr ⟨d.col _ u,u⟩)
  exact ⟨d.compareIx g u lo,d.compareIx u h hi⟩

noncomputable def net (E : Edge P V) (vs : List V) :=
  select (square vs) (fun z => unionNet E z.1 z.2)

theorem arc (d : Data E s ps vs) :
    (x,y) ∈ net E vs ↔ unionNet E x y := by
  refine ⟨fun m => (sel.mp m).2,fun e => sel.mpr ⟨?_,e⟩⟩
  obtain ⟨_,g⟩ := e
  exact inSquare.mpr ⟨d.col _ (d.sys.support g.1).1,d.col _ (d.sys.support g.1).2⟩

theorem many (d : Data E s ps vs) (o : Strict A) (a : Absolute E) :
    s.length ≤ ps.length+(net E vs).length := by
  have c : Hop.Cover E s (net E vs) 0 := by
    intro r x y e
    obtain ⟨z,b⟩ := d.successor e
    exact .inr ⟨x,⟨z,(arc d).mpr ⟨r,b⟩,b.1⟩,Nat.le_refl _,d.rise e⟩
  have h := Dye.mon (s:=ps) (fun r _ => localCount d c r)
  rw [Time.Nest.totalMass d.labels d.row,Dye.scale,Dye.add,Dye.const,Nat.mul_one,
    Time.Nest.totalMass (l:=marks E s (net E vs)) d.labels (fun z m => d.row z (sel.mp m).1)] at h
  have := Hop.charge (S:=net E vs) d o (Offline.order o a)
  omega

theorem forced (d : Data E s ps vs) (a : Absolute E) (e : NextEdge E r x y)
    (t : Tips E s r u v) (b : Route (unionNet E) u v m)
    (w : Nat → V) (i : w 0=u) (j : w m=v)
    (st : ∀ z, z<m → unionNet E (w z) (w (z+1))) :
    ∃ z, z<m ∧ (w z,w (z+1))=(x,y) := by
  have safe : NoBypass E (m+1) := by
    rintro _ _ ⟨q,_,_,h⟩
    exact Strong.fromWalk (A:=(· ≠ ·))
      ⟨h.pos,h.river,h.step,h.diff,h.diff⟩ (fun {_ _} edge => a (r:=q) edge)
  exact (d.guard (L:=m) safe e).2 u v (t.2.2 x (d.sys.support e.1).1).1
    ((t.2.2 y (d.sys.support e.1).2).2.imp_left Eq.symm) ⟨_,Nat.le_refl _,b⟩ m (by omega) w i j st

end Bridge.Clean.Origin
