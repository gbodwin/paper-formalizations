import OrderedRing
set_option autoImplicit false
namespace Bridge.Clean.Time
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {k n p T I : Nat} {t : List (Tile P V)} {ps : List P} {vs : List V}

structure Network (ps : List P) (t : List (Tile P V)) (A : P → P → Prop) (k : Nat) : Prop where
  nd : t.Nodup
  ord : Strict A
  fits : ∀ i ∈ t, i.l ∈ square ps ∧ i.r ∈ square ps
  good : ∀ i ∈ t, i.l.1 ≠ i.l.2 ∧ i.r.1 ≠ i.r.2 ∧ apart i.l i.r
  left : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.l=j.l → apart i.r j.r
  right : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.r=j.r → apart i.l j.l
  simple : ∀ i ∈ t, ∀ j ∈ t, i.l=j.l → i.r=j.r → i=j
  ban : Ban t A k

theorem Family.net (b : Family s t) (D : Data E s ps vs) (d : Law E A s k) :
    Network ps t A k := by
  refine ⟨b.nd,d.ord,?_,?_,fun _ a _ c => b.rigid d a c,fun _ a _ c => b.rigid' d a c,
    fun _ a _ c => b.simple d a c,b.ban d⟩
  · intro i m
    obtain ⟨⟨_,a,c⟩,⟨_,e,f⟩,_⟩ := b.ok i m
    exact ⟨inSquare.mpr ⟨D.row (_,_) a,D.row (_,_) c⟩,inSquare.mpr ⟨D.row (_,_) e,D.row (_,_) f⟩⟩
  intro i m
  obtain ⟨a,c,e⟩ := b.ok i m
  exact ⟨a.1,c.1,e⟩

theorem Network.unique (net : Network ps t A k) (hk : 4 ≤ k)
    {x y z w : Tile P V} (mx : x ∈ t) (my' : y ∈ t) (mz : z ∈ t) (mw : w ∈ t)
    (xy : x.r=y.r) (zw : z.r=w.r) (xw : x.l=w.l) (yz : y.l=z.l)
    (ne : x ≠ y) : x=w := by
  by_cases e : x.r=w.r
  · exact net.simple _ mx _ mw xw e
  have ac := net.right _ mx _ my' ne xy
  have diff : x.l ≠ y.l := fun h => ne (net.simple _ mx _ my' h xy)
  have xw' : x ≠ w := fun h => e (congrArg Tile.r h)
  have yz' : y ≠ z := fun h => e (xy.trans ((congrArg Tile.r h).trans zw))
  have zw' : z ≠ w := fun h => diff (xw.trans ((congrArg Tile.l h.symm).trans yz.symm))
  have ad : apart x.l w.r := xw.symm ▸ (net.good _ mw).2.2
  have bc : apart x.r y.l := xy.symm ▸ (net.good _ my').2.2.rev
  have cd : apart y.l w.r := by rw [yz,← zw]; exact (net.good _ mz).2.2
  exact False.elim (net.ban.square net.ord hk mx my' mz mw
    ⟨xw',.inl ⟨rfl,xw.symm⟩⟩ ⟨ne,.inr ⟨rfl,xy.symm⟩⟩
    ⟨yz',.inl ⟨rfl,yz.symm⟩⟩ ⟨zw',.inr ⟨zw,rfl⟩⟩
    (net.good _ mx).2.2 ac ad bc (net.left _ mx _ mw xw' xw) cd)

theorem Network.cap (net : Network ps t A k) (hk : 4 ≤ k) :
    (collisions t Tile.r).length ≤ (ps.length*ps.length)*(ps.length*ps.length) := by
  rw [← sqLength,← sqLength]
  apply cardMap (f := fun z => (z.1.l,z.2.l)) (sub.nodup (sqND net.nd))
  · intro z m
    obtain ⟨a,b⟩ := inSquare.mp (sel.mp m).1
    exact inSquare.mpr ⟨(net.fits _ a).1,(net.fits _ b).1⟩
  rintro ⟨x,y⟩ m ⟨w,z⟩ n e
  obtain ⟨a,xy,ne⟩ := sel.mp m
  obtain ⟨b,wz,_⟩ := sel.mp n
  obtain ⟨mx,my'⟩ := inSquare.mp a
  obtain ⟨mw,mz⟩ := inSquare.mp b
  obtain ⟨xw,yz⟩ := Prod.mk.inj e
  have e' := net.unique hk mx my' mz mw xy wz.symm xw yz ne
  exact Prod.ext e' (net.simple _ my' _ mz yz (xy.symm.trans ((congrArg Tile.r e').trans wz)))

theorem Network.cubic (net : Network ps t A k) (hk : 4 ≤ k) :
    t.length ≤ 4*(ps.length*ps.length*ps.length) := by
  have h := (collisionBudget net.nd (f := Tile.r) (l := square ps)
    (fun _ m => (net.fits _ m).2) _ (net.cap hk)).2
  rw [sqLength] at h
  by_cases e : ps.length=0
  · rw [e] at h ⊢; simp [Nat.mul_eq_zero] at h ⊢; exact h
  rcases h with a|a
  · exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))
  apply Nat.mul_self_le_mul_self_iff.mp
  apply Nat.le_trans a
  rw [Nat.mul_mul_mul_comm 4 (ps.length*ps.length*ps.length)]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 8 ≤ 4*4 by decide))
  exact Nat.le_of_eq (by ac_rfl)

def NetCap (p k B : Nat) := ∀ (P V : Type) (ps : List P) (t : List (Tile P V))
  (A : P → P → Prop), ps.Nodup → ps.length=p → Network ps t A k → t.length ≤ B

theorem reduced {B : Nat} (opt : Feasible true n p k T) (hk : 2 ≤ k)
    (bound : NetCap p k B) : T ≤ 3*n + 4*B := by
  obtain ⟨_,_,_,_,_,_,_,mode,D,f,rfl,rfl,rfl⟩ := opt
  obtain ⟨t,b,le⟩ := pack D.nd D.col
  have := bound _ _ _ _ _ D.labels rfl (b.net D (law D mode f hk))
  omega

theorem cubicBeta (opt : Feasible true n p k T) (hk : 4 ≤ k) :
    T ≤ 3*n + 16*(p*p*p) := by
  have := reduced (B := 4*(p*p*p)) opt (by omega)
    (fun _ _ _ _ _ _ e b => by rw [← e]; exact b.cubic hk)
  omega

theorem comparison (opt : Maximum true n p k T) (best : InfiniteMax true n p I)
    (hk : 4 ≤ k) (hp : 2 ≤ p) (small : p*p*p ≤ n) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 19*n ∧ 2*T ≤ 19*I := by
  have lo := best.2 _ (twinFeasible true n p p hp)
  have hi := cubicBeta opt.1 hk
  exact ⟨lo,opt.2 _ (feasibleForever best.1 k),by omega,by omega⟩
end Bridge.Clean.Time
