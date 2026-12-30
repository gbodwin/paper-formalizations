import StrongCore
set_option autoImplicit false
namespace Bridge.Clean.Strong
open Hop Hop.Core Distance Distance.Online
variable {n p T k m h i C : Nat} {V P R : Type} {c : Scale R}
  {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V}

theorem rowMoment (d : Data E s ps vs) (o : Strict A) (sep : Separated E A)
    (dag : DAG E) : s.length*s.length ≤ ps.length*(s.length+vs.length*vs.length) := by
  apply Nat.le_trans (Time.Nest.sumCol d.nd d.labels d.row)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  rw [← sqLength]
  obtain ⟨rank,rise⟩ := dag
  apply cardMap (f:=fun z => (z.1.2,z.2.2)) (sub.nodup (sqND d.nd))
  · intro z hz
    have a := inSquare.mp (sel.mp hz).1
    exact inSquare.mpr ⟨d.col _ a.1,d.col _ a.2⟩
  rintro ⟨⟨q,x⟩,⟨r,y⟩⟩ u ⟨⟨a,z⟩,⟨b,w⟩⟩ v eq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  change x=z at h₁
  change y=w at h₂
  subst z w
  obtain ⟨g,j,ne⟩ := sel.mp u
  obtain ⟨l,t,_⟩ := sel.mp v
  change q=r at j
  change a=b at t
  subst r b
  have xy : x≠y := by rintro rfl; exact ne rfl
  obtain ⟨qx,qy⟩ := inSquare.mp g
  obtain ⟨ax,ay⟩ := inSquare.mp l
  have qa : q=a := by
    rcases d.sys.total qx qy xy with e|e <;> rcases d.sys.total ax ay xy with f|f
    · exact Hop.owner o sep e f
    · exact False.elim (Nat.lt_asymm (rise e) (rise f))
    · exact False.elim (Nat.lt_asymm (rise e) (rise f))
    exact Hop.owner o sep e f
  subst a
  rfl

theorem theorem28 (hn : 0<n) (hp : 0<p) (a : Admits n p T)
    {u v : Nat} (cover : n*(p*p) ≤ u*u) (cover' : p*(n*n) ≤ v*v) :
    T ≤ 11*n+4*u ∧ T ≤ 2*(p+v) := by
  refine ⟨Gap.radius (oldBound a _) cover,?_⟩
  obtain ⟨j,b,_,w⟩ := corollary47 hn hp a
  obtain ⟨_,_,_,_,_,_,_,d,o,_,dag,f,rfl,rfl,rfl⟩ := b
  obtain ⟨rank,up⟩ := dag
  have sep := aligned d.sys.orders o (uncap d f) rank up
  have e := rowMoment d o sep ⟨rank,up⟩
  rw [Nat.mul_add] at e
  exact Nat.le_trans w (Nat.mul_le_mul_left _ (Time.Nest.root
    (Nat.le_trans e (Nat.add_le_add_left cover' _))))

theorem baseline (hn : 0<n) (hp : 0<p) (a : Opt n p T) : n ≤ T ∧ p ≤ T := by
  obtain ⟨_,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  obtain ⟨_,b,g⟩ := dagLine hn hp
  have := identity hn rp a
  exact ⟨Nat.le_trans g (a.2 _ (acyclicTest b)),by omega⟩

/-- Integral slope-grid lower bound. The first two terms absorb rounding. -/
theorem theorem29 (hn : 0<n) (hp : 0<p) (a : Opt n p T) :
    n ≤ T ∧ p ≤ T ∧ n*n*(p*p) ≤ (33*T)^3 := by
  obtain ⟨nt,pt⟩ := baseline hn hp a
  refine ⟨nt,pt,?_⟩
  by_cases big : n*n≤p
  · have b : n*n*(p*p) ≤ p^3 := by
      rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (p*p)]
      exact Nat.mul_le_mul_right _ big
    exact Nat.le_trans b (Nat.pow_le_pow_left (by omega) _)
  have hn' : 2≤n := by
    by_cases t : n=1
    · subst n; simp at big; omega
    omega
  obtain ⟨k,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  have g := identity hn rp a
  obtain ⟨d,b,min'⟩ := leastSize (fun i => p*p < i^3*n) (p*p+1)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_self_pow (by decide : (3:Nat)≠0) _)
        (Nat.le_mul_of_pos_right _ hn)))
  have cost : d*n ≤ 33*T := by
    by_cases small : d≤1
    · have := Nat.mul_le_mul_right n small
      rw [Nat.one_mul] at this
      omega
    have lo : (d-1)^3*n ≤ p*p := Nat.le_of_not_lt (fun x => by have := min' _ x; omega)
    have cost := Online.absorb (estimate rp.1 hn' hp (by omega)) hn' (by omega) lo
    rw [Nat.sub_mul,Nat.one_mul] at cost
    omega
  calc
    _ ≤ n*n*(d^3*n) := Nat.mul_le_mul_left _ (Nat.le_of_lt b)
    _ = (d*n)^3 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_left cost _

theorem theorem49All (u : DenseScale c) (tr : Translations c) (hn : 2≤n)
    (b : Definition20 c n p h) (a : Admits n p T) : T ≤ 15*(p*h) := by
  by_cases fit : p≤n*n
  · exact theorem49 u tr hn fit b a
  have hpos := positiveBound u b.exact hn
  have := Nat.le_mul_of_pos_right p hpos
  have := area (oldBound a _)
  omega

theorem theorem49Paper (u : DenseScale c) (tr : Translations c) (hn : 2≤n)
    (b : PaperHopBound c n p h) (a : Admits n p T) : T ≤ 15*(p*h) :=
  theorem49All u tr hn b.relax a

end Bridge.Clean.Strong
