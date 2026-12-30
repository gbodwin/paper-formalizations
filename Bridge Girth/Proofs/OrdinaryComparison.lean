import OrdinaryCount
set_option autoImplicit false
namespace Bridge.Clean.Strong.Compare
variable {P V : Type} {s : Rows P V} {E : Edge P V} {ps : List P} {vs : List V}
  {k n p T U B L D : Nat}

theorem budget (d : Data E s ps vs) (free : Free E All k) (hk : 3≤k)
    (lin : Linear E) (half : T ≤ 2*s.length) (l : 6*(ps.length*L)≤T)
    (g : 6*(vs.length*D)≤T) :
    T*D*L ≤ 12*(ps.length*vs.length) := by
  obtain ⟨t,ll,rr,st,_,_,cost,a,b,left,right⟩ :=
    peel Prod.fst Prod.snd L D s ps vs d.row d.col
  have small : T ≤ 6*t.length := by omega
  have z := countLower (st.nodup d.nd) (fun i h => left _ (a i h)) (fun i h => right _ (b i h))
  have u := Nat.le_trans z (countUpper d free hk lin st)
  have v := Nat.mul_le_mul_right L (Nat.mul_le_mul_right D small)
  rw [Nat.mul_assoc 6, Nat.mul_assoc 6] at v
  omega

theorem division (pos : 0<n) (big : 6*n≤T) :
    6*(n*(T/(6*n))) ≤ T ∧ T ≤ 12*(n*(T/(6*n))) := by
  rw [← Nat.mul_assoc]
  refine ⟨Nat.mul_div_le _ _,?_⟩
  have x := Nat.lt_mul_div_succ T (by omega : 0<6*n)
  rw [Nat.mul_succ,Nat.mul_assoc] at x
  have d : 1 ≤ T/(6*n) := (Nat.le_div_iff_mul_le (by omega : 0<6*n)).mpr (by omega)
  have := Nat.mul_le_mul_left n d
  rw [Nat.mul_one] at this
  omega

/-- A quantitative version of v4 Theorem 80. The thinning step occurs
before deletion of low-degree vertices and short rows. No splits. -/
theorem theorem80 (hn : 0<n) (hp : 0<p) (feas : Feasible false n p k T)
    (hk : 3≤k) (bigN : 6*n≤T) (bigP : 6*p≤T) :
    T^3 ≤ 1728*(n*n*(p*p)) := by
  obtain ⟨_,_,E,A,s,ps,vs,mode,d,free,rfl,rfl,rfl⟩ := feas
  change A = All at mode
  subst A
  obtain ⟨rank,inj⟩ := ranking ps
  let K := Bridge.keep E rank
  have half := halfSize d.nd (d.sys.halfKeep free hk rank)
  obtain ⟨g,lo⟩ := division hn bigN
  obtain ⟨l,hi⟩ := division hp bigP
  have b := budget (d.filtered K) (free.restrictTo K) hk (d.linear rank inj) half l g
  let D := s.length/(6*vs.length)
  let L := s.length/(6*ps.length)
  calc
    _ = s.length*(s.length*s.length) := by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]
    _ ≤ s.length*(12*(vs.length*D)*(12*(ps.length*L))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul lo hi)
    _ = (12*12)*(vs.length*ps.length)*(s.length*D*L) := by ac_rfl
    _ ≤ (12*12)*(vs.length*ps.length)*(12*(ps.length*vs.length)) := Nat.mul_le_mul_left _ b
    _ = _ := by rw [show (1728:Nat)=12*12*12 by decide];ac_rfl

theorem finiteComparison (hn : 0<n) (hp : 0<p) (sys : Feasible false n p k T)
    (hk : 3≤k) (strong : Opt n p B) : T ≤ 396*B := by
  obtain ⟨a,b,c⟩ := theorem29 hn hp strong
  by_cases g : 6*n≤T
  · by_cases h : 6*p≤T
    · apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      refine Nat.le_trans (theorem80 hn hp sys hk g h) ?_
      rw [show (396:Nat)=12*33 by decide,Nat.mul_assoc 12 33 B,Nat.mul_pow 12]
      exact Nat.mul_le_mul_left 1728 c
    omega
  omega

/-- All positive budgets. The two extrema need not be attained on the same incidences. -/
theorem infiniteComparison (hn : 0<n) (hp : 0<p) (ordinary : InfiniteMax false n p U)
    (strong : Opt n p B) : U ≤ 396*B :=
  finiteComparison hn hp (feasibleForever ordinary.1 3) (Nat.le_refl _) strong

end Bridge.Clean.Strong.Compare
