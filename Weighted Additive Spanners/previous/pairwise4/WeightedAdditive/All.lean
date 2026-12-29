import WeightedAdditive.Cover
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

theorem ceilRoot {n k : ℕ} (hk : k ≠ 0) :
    ∃ q : ℕ, n ≤ q^k ∧ q^k ≤ 2^k*n := by
  have h : ∃ q, n ≤ q^k := ⟨n,Nat.le_self_pow hk n⟩
  let q := Nat.find h
  refine ⟨q,Nat.find_spec h,?_⟩
  by_cases hq : q ≤ 1
  · have ht := Nat.pow_le_pow_left hq k
    rw [one_pow] at ht
    by_cases hn : n = 0
    · have hz : q ≤ 0 := Nat.find_min' h (by simp [hn])
      simp [Nat.eq_zero_of_le_zero hz,hk]
    exact ht.trans (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
  have hsmall : (q-1)^k < n := Nat.lt_of_not_ge (Nat.find_min h (show q-1 < q by omega))
  calc
    _ ≤ (2*(q-1))^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hsmall.le

variable [Fintype V]

theorem theorem6 (G : Graph V) (S : Finset V) :
    ∃ H, Spans G H (S ×ˢ S) (4*G.W) ∧ #H^2 ≤ (14*Fintype.card V)^2 * #S := by
  obtain ⟨q,lo,hi⟩ := ceilRoot (n := #S) (k := 2) (by decide)
  by_cases h : q = 0
  · simp [h] at lo
    subst S
    exact ⟨∅,by simp [Spans]⟩
  obtain ⟨H,sp,sz⟩ := subset_param G S (by omega : 0 < q) lo
  refine ⟨H,sp,(Nat.pow_le_pow_left sz 2).trans ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ hi).trans (by apply le_of_eq; ring)

theorem stars (G : Graph V) (d : ℕ) :
    ∃ (R : Finset V) (H : Ed V), d*#R ≤ Fintype.card V ∧ H ⊆ G.E ∧
      #H ≤ Fintype.card V*d + Fintype.card V ∧
      ∀ u v, s(u,v) ∈ G.E → s(u,v) ∉ H → ∃ r ∈ R, s(u,r) ∈ H := by
  obtain ⟨R,T,_,sz,ct,hits⟩ := cover (nbr G.E) univ 1 d
  simp only [one_mul,card_univ] at sz ct
  let B := T.biUnion fun x => (nbr G.E x).image fun y => s(x,y)
  have sb : B ⊆ G.E := by
    intro e he
    obtain ⟨x,_,h⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_nbr.mp hy
  have cb : #B ≤ Fintype.card V*d :=
    card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans ct)
  let C := fun x (H : Ed V) => x ∉ T → ∃ r ∈ R, s(x,r) ∈ H
  have one : ∀ x ∈ (univ : Finset V), ∃ A ⊆ G.E, #A ≤ 1 ∧ C x A := by
    intro x hx
    by_cases h : x ∈ T
    · exact ⟨∅,empty_subset _,by simp,fun hn => (hn h).elim⟩
    obtain ⟨r,hr,e⟩ := hits x hx h
    exact ⟨{_},singleton_subset_iff.mpr (mem_nbr.mp e),by simp,fun _ =>
      ⟨r,hr,mem_singleton_self _⟩⟩
  have mono : ∀ i (A D : Ed V), A ⊆ D → C i A → C i D := by
    intro i A D sub h hi
    obtain ⟨y,e,t⟩ := h hi
    exact ⟨y,e,sub t⟩
  obtain ⟨H,sub,ch,hit⟩ := batch mono one
  simp only [card_univ,mul_one] at ch
  refine ⟨R,B ∪ H,sz,union_subset sb sub,(card_union_le ..).trans (Nat.add_le_add cb ch),?_⟩
  intro u v e ne
  have ht : u ∉ T := fun hu => ne (mem_union_left _ (mem_biUnion.mpr
    ⟨u,hu,mem_image_of_mem _ (mem_nbr.mpr e)⟩))
  obtain ⟨r,hr,er⟩ := hit u (mem_univ _) ht
  exact ⟨r,hr,mem_union_right _ er⟩

omit [Fintype V] in
theorem viaTree (h : ∀ x, Reach G x z → Can G H x z (dist G x z)) (p : Path G F x y a i A Z)
    {v : V} (hv : v ∈ Z) (e : s(v,z) ∈ G.E) : Can G H x y (a + 2*G.W) := by
  obtain ⟨_,_,_,_,_,_,_,_,l,q,eq,_,_,_⟩ := p.cut hv
  have b := ((l.use l.sub).add (Can.edge e e))
  have c := ((q.rev.use q.sub).add (Can.edge e e))
  exact ((h x ⟨_,b⟩).add (h y ⟨_,c⟩).rev).weaken (by linarith [G.bound _ e,b.lower,c.lower])

omit [Fintype V] in
theorem bridge (hs : H ⊆ G.E) {R : Finset V} (sp : Spans G H (R ×ˢ R) (4*G.W))
    {r t : V} (hr : r ∈ R) (ht : t ∈ R) (e : s(x,r) ∈ H) (f : s(y,t) ∈ H)
    (mid : Can G G.E x y a) : Can G H x y (a + 8*G.W) := by
  have m := (((Can.edge (hs e) (hs e)).rev.add mid).add (Can.edge (hs f) (hs f)))
  have q : Can G H r t (dist G r t + 4*G.W) :=
    sp.2 (r,t) (mem_product.mpr ⟨hr,ht⟩) ⟨_,m⟩
  exact (((Can.edge (hs e) e).add q).add (Can.edge (hs f) f).rev).weaken
    (by linarith [m.lower,G.bound _ (hs e),G.bound _ (hs f)])

omit [Fintype V] in
theorem endsBridge {R : Finset V}
    (hit : ∀ u v, s(u,v) ∈ G.E → s(u,v) ∉ F → ∃ r ∈ R, s(u,r) ∈ F)
    (sp : Spans G F (R ×ˢ R) (4*G.W)) (p : Path G F x y a i A Z) :
    Can G F x y (a+8*G.W) := by
  by_cases h : i = 0
  · subst i; exact p.zero.weaken (by linarith [G.nonneg])
  obtain ⟨u,v,b,c,_,_,e,ne,l,q,eq,_,_⟩ := p.first (by omega)
  obtain ⟨r,hr,er⟩ := hit u v e ne
  obtain ⟨c',le,_,_,q'⟩ := q.rev
  obtain ⟨k,t⟩ := q'.change F
  by_cases hk : k = 0
  · subst k
    obtain ⟨s,hs,es⟩ := hit v u (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
    have mid := bridge sp.1 sp hr hs er es (Can.edge e e)
    exact ((l.add mid).add t.zero.rev).weaken (by linarith)
  obtain ⟨w,z,_,_,_,_,f,nf,l',q'',eq',_,_⟩ := t.first (by omega)
  obtain ⟨s,hs,es⟩ := hit w z f nf
  have mid := bridge sp.1 sp hr hs er es (((Can.edge e e).add q''.rev).add (Can.edge f f).rev)
  exact ((l.add mid).add l'.rev).weaken (by linarith)

theorem all_param (G : Graph V) {d : ℕ} (hd : 0 < d) (k : ℕ)
    (hn : Fintype.card V ≤ d^(k+1)) (mode : k = 1 ∨ k = 2) :
    ∃ H, Spans G H univ (if k = 1 then 2*G.W else 8*G.W) ∧
      #H ≤ 9*Fintype.card V*d := by
  obtain ⟨R,F,sz,sf,cf,hit⟩ := stars G d
  have cr := Nat.le_of_mul_le_mul_left (sz.trans (hn.trans (le_of_eq (pow_succ' d k)))) hd
  have size : ∀ B : Ed V, #B ≤ 7*Fintype.card V*d → #(F ∪ B) ≤ 9*Fintype.card V*d := by
    intro B h
    have hnd := Nat.mul_le_mul_left (Fintype.card V) (show 1 ≤ d from hd)
    rw [mul_one] at hnd
    rw [mul_assoc] at h ⊢
    have := card_union_le F B
    omega
  rcases mode with rfl|rfl
  · obtain ⟨B,sb,cb,h⟩ := trees G R
    rw [pow_one] at cr
    have le := cb.trans (Nat.mul_le_mul_right _ cr)
    rw [mul_comm d] at le
    refine ⟨F ∪ B,⟨union_subset sf sb,?_⟩,size B (by rw [mul_assoc]; omega)⟩
    rintro ⟨x,y⟩ _ reach
    obtain ⟨i,A,Z,p⟩ := geodesic F (G := G) (x := x) (y := y) reach
    by_cases hi : i = 0
    · subst i
      exact (p.zero.mono subset_union_left).weaken (by simp; linarith [G.nonneg])
    obtain ⟨u,v,_,_,hu,_,e,ne,_⟩ := p.first (by omega)
    obtain ⟨r,hr,er⟩ := hit u v e ne
    exact (viaTree (h r hr) p hu (sf er)).mono subset_union_right
  obtain ⟨B,sp,cb⟩ := subset_param G R hd cr
  have sub := union_subset sf sp.1
  refine ⟨F ∪ B,⟨sub,?_⟩,size B cb⟩
  rintro ⟨x,y⟩ _ reach
  obtain ⟨_,_,_,p⟩ := geodesic (F ∪ B) (G := G) (x := x) (y := y) reach
  refine endsBridge (R := R) ?_ ⟨sub,fun i h r => (sp.2 i h r).mono subset_union_right⟩ p
  intro u v e hn
  obtain ⟨r,hr,er⟩ := hit u v e (fun hv => hn (mem_union_left _ hv))
  exact ⟨r,hr,mem_union_left _ er⟩


theorem all_power (G : Graph V) (k : ℕ) (mode : k = 1 ∨ k = 2) :
    ∃ H, Spans G H univ (if k = 1 then 2*G.W else 8*G.W) ∧
      #H^(k+1) ≤ (18*Fintype.card V)^(k+1)*Fintype.card V := by
  obtain ⟨q,lo,hi⟩ := ceilRoot (n := Fintype.card V) (k := k+1) (by omega)
  by_cases hq : q = 0
  · simp [hq] at lo
    have hu : (univ : Finset (V × V)) = ∅ := card_eq_zero.mp (by simp [lo])
    exact ⟨∅,by simp [hu,Spans]⟩
  obtain ⟨H,sp,sz⟩ := all_param G (by omega : 0 < q) k lo mode
  refine ⟨H,sp,(Nat.pow_le_pow_left sz _).trans ?_⟩
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hi).trans
  rw [← mul_assoc,← mul_pow]
  exact le_of_eq (by ring)

theorem theorem10 (G : Graph V) :
    ∃ H, Spans G H univ (2*G.W) ∧ #H^2 ≤ (18*Fintype.card V)^2*Fintype.card V :=
  all_power G 1 (.inl rfl)

theorem theorem12 (G : Graph V) :
    ∃ H, Spans G H univ (8*G.W) ∧ #H^3 ≤ (18*Fintype.card V)^3*Fintype.card V :=
  all_power G 2 (.inr rfl)

end WA
