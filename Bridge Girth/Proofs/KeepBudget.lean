import KeepMass
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}

theorem restrictTest (t : Rows P V) (h : Excludes E A k) : Excludes (restrict E (inc t)) A k := by
  intro r m v e z w
  exact h z (r:=r) (v:=v) (e:=e)
    ⟨w.pos,w.river.1,fun i j => (w.step i j).1,w.prior,w.diff⟩

theorem lemma76 (sub : SystemAt o n p k T) (hn : a≤n) (hp : b≤p) :
    ∃ U, SystemAt o a b k U ∧ a*b*T≤n*p*U := by
  obtain ⟨P,V,E,A,s,ps,vs,mo,d,h,rfl,rfl,rfl⟩ := sub
  obtain ⟨t,l,ts,ll,le,tl,j⟩ := keep s ps Prod.fst d.labels hp d.row
  obtain ⟨u,m,ut,mm,me,um,r⟩ := keep t vs Prod.snd d.vertices hn
    (fun x i => d.col x (ts.subset i))
  have us := ut.trans ts
  have sys := d.sys.restrictTo (inc u)
  have eq : (fun q x => inc s q x ∧ inc u q x) = inc u := by
    funext q x; exact propext ⟨And.right,fun a => ⟨us.subset a,a⟩⟩
  rw [eq] at sys
  have data : Data (restrict E (inc u)) u l m :=
    ⟨sys,us.nodup d.nd,ll.nodup d.labels,mm.nodup d.vertices,fun x i => tl _ (ut.subset i),um⟩
  refine ⟨u.length,⟨_,_,_,_,_,_,_,mo,data,restrictTest u h,me,le,rfl⟩,?_⟩
  rw [Nat.mul_assoc,Nat.mul_comm vs.length,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left a j)
  rw [Nat.mul_left_comm a ps.length]
  exact Nat.mul_le_mul_left _ r

theorem subsample (sub : Starting o n p k T) (hn : a≤n) (hp : b≤p) :
    ∃ U, Starting o a b k U ∧ a*b*T≤n*p*U := by
  obtain ⟨U,h,t⟩ := lemma76 (FiniteScope.original.mp sub) hn hp
  exact ⟨U,FiniteScope.original.mpr h,t⟩
end Bridge.Clean.Budget
