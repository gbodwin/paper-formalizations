import WingCover
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {X Y P V : Type} {s t : Rows P V} {ps : List P} {vs : List V}
  {E : Edge P V} {A : P → P → Prop} {n p T k C : Nat} {o : Bool}

structure Shape (s : List X) (f : X → Y) (l : List Y) (n T C : Nat) : Prop where
  nd : l.Nodup
  cover : ∀ x∈s, f x∈l
  budget : l.length≤n
  large : n≤4*C*l.length
  bound : ∀ y∈l, T≤4*C*(n*mass s f y) ∧ n*mass s f y≤2*T
  regular : ∀ y∈l, s.length≤8*C*(l.length*mass s f y) ∧
      l.length*mass s f y≤8*C*s.length

theorem shape {u : List X} {l : List Y} {f : X → Y}
    (nd : l.Nodup) (fit : ∀ x∈u, f x∈l) (cap : l.length≤n)
    (lc : 0<C) (pos : 0<T) (lo : T≤2*C*u.length)
    (lower : ∀ y∈l, T/(4*C*n)<mass u f y)
    (upper : ∀ y∈l, n*mass u f y≤2*T) :
    Shape u f l n T C := by
  have size : 0<u.length := by
    apply Nat.pos_of_ne_zero
    intro z; rw [z,Nat.mul_zero] at lo;omega
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil u (List.length_pos_iff.mp size)
  have pn := Nat.lt_of_lt_of_le (List.length_pos_of_mem (fit x m)) cap
  let a := T/(4*C*n)+1
  have low : T≤4*C*(n*a) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.mul_pos (by decide) lc) pn))
  let b := (2*T)/n
  have top : n*b≤2*T := Nat.mul_div_le _ _
  have bound : u.length≤l.length*b :=
    capacity _ _ _ _ fit (fun y i => (Nat.le_div_iff_mul_le pn).mpr
      (by rw [Nat.mul_comm];exact upper y i))
  have q := Nat.le_trans (Nat.mul_le_mul_left n bound)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left l.length top :
      n*(l.length*b)≤l.length*(2*T))
  refine ⟨nd,fit,cap,?_,fun y i => ⟨Nat.le_trans low
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lower y i))),upper y i⟩,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    apply Nat.le_trans (Nat.mul_le_mul_left n lo)
    rw [Nat.mul_left_comm n]
    apply Nat.le_trans (Nat.mul_le_mul_left _ q)
    exact Nat.le_of_eq (by rw [show 4=2*2 by decide]; ac_rfl)
  intro y i
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pn
    apply Nat.le_trans q
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
      (Nat.le_trans low (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lower y i))))))
    exact Nat.le_of_eq (by rw [show 8=2*4 by decide];ac_rfl)
  · apply Nat.le_trans (Nat.mul_le_mul_right _ cap)
    have z := upper y i
    rw [Nat.mul_assoc 2] at lo
    rw [Nat.mul_assoc 8]
    omega

def Clean (o : Bool) (n p k T C : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Mode o A ∧ Data E s ps vs ∧ Free E A k ∧
      s.length≤T ∧ T≤2*C*s.length ∧
      Shape s Prod.fst ps p T C ∧ Shape s Prod.snd vs n T C

theorem fee {q : Nat} (a : q≤n) (C T : Nat) : 4*C*(q*(T/(4*C*n)))≤T := by
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) (Nat.mul_div_le _ _)

theorem clean (d : Data E s ps vs) (mo : Mode o A)
    (hp : ps.length≤p) (hn : vs.length≤n) (lc : 0<C) (pos : 0<T) (hi : s.length≤T)
    (r : ∀ y∈ps, p*mass s Prod.fst y ≤ 2*T)
    (c : ∀ y∈vs, n*mass s Prod.snd y ≤ 2*T)
    (ts : t.Sublist s) (lo : T≤C*t.length) (free : Free (restrict E (inc t)) A k) :
    Clean o n p k T C := by
  obtain ⟨u,l,w,ut,lp,wv,pay,fu,gu,fl,gl⟩ :=
    peel Prod.fst Prod.snd (T/(4*C*p)) (T/(4*C*n)) t ps vs
      (fun z i => d.row z (ts.subset i)) (fun z i => d.col z (ts.subset i))
  have us := ut.trans ts
  have dat : Data (restrict E (inc u)) u l w := by
    refine ⟨?_,us.nodup d.nd,lp.nodup d.labels,wv.nodup d.vertices,fu,gu⟩
    have sys := d.sys.restrictTo (inc u)
    have eq : (fun q x => inc s q x ∧ inc u q x) = inc u := by
      funext q x;exact propext ⟨fun i => i.2,fun i => ⟨us.subset i,i⟩⟩
    rwa [eq] at sys
  have a := Nat.le_trans us.length_le hi
  have b : T≤2*C*u.length := by
    have y := Nat.mul_le_mul_left (4*C) pay
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_assoc 4 C t.length,Nat.mul_assoc 4 C u.length] at y
    have := fee hp C T
    have := fee hn C T
    rw [Nat.mul_assoc]
    omega
  have ff : Free (restrict E (inc u)) A k := by
    have eq : restrict (restrict E (inc t)) (inc u) = restrict E (inc u) := by
      funext q x y
      exact propext ⟨fun i => ⟨i.1.1,i.2⟩,fun i =>
        ⟨⟨i.1,ut.subset i.2.1,ut.subset i.2.2⟩,i.2⟩⟩
    rw [←eq];exact free.restrictTo _
  exact ⟨_,_,_,_,_,_,_,mo,dat,ff,a,b,
    shape dat.labels fu (Nat.le_trans lp.length_le hp) lc pos b fl
      (fun y i => Nat.le_trans (Nat.mul_le_mul_left _ (mono us)) (r y (lp.subset i))),
    shape dat.vertices gu (Nat.le_trans wv.length_le hn) lc pos b gl
      (fun y i => Nat.le_trans (Nat.mul_le_mul_left _ (mono us)) (c y (wv.subset i)))⟩
end Bridge.Clean.Wing
