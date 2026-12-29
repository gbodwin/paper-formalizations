import WeightedAdditive.Amplify
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable {α : Type}

theorem Law.union_bound (μ : Law α) (A B : α → Ed V) (u v : ℝ)
    (ha : μ.avg (fun z => (#(A z) : ℝ)) ≤ u) (hb : μ.avg (fun z => (#(B z) : ℝ)) ≤ v) :
    μ.avg (fun z => (#(A z ∪ B z) : ℝ)) ≤ u+v := by
  apply le_trans _ (add_le_add ha hb)
  rw [← μ.add]
  exact μ.mono (fun z => by exact_mod_cast card_union_le (A z) (B z))

def reciprocal (d : ℕ) (hd : 0 < d) : Rate :=
  ⟨1/d,by positivity,(div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    (by rw [one_mul]; exact_mod_cast (show 1 ≤ d from hd))⟩

variable [Fintype V] {μ : Law (Finset V)} {q : ℕ}
local notation "n" => Fintype.card V

theorem randomSubset (G : Graph V) (hq : 0 < q)
    (h : μ.avg (fun R => (#R : ℝ)) ≤ (q:ℝ)^2) :
    ∃ B : Finset V → Ed V, (∀ R, Spans G (B R) (R ×ˢ R) (4*G.W)) ∧
      μ.avg (fun R => (#(B R) : ℝ)) ≤ 14*n*q := by
  choose B sp sz using theorem6 G
  refine ⟨B,sp,?_⟩
  by_cases hn : n = 0
  · have eq : ∀ R, #(B R) = 0 := by
      intro R
      have t := sz R
      simp [hn] at t
      simp [t]
    simp only [eq,hn,Nat.cast_zero,Law.const,mul_zero,zero_mul,le_refl]
  let D : ℝ := 14*n*q
  have hp : 0 < D := by unfold D; positivity
  have point (R : Finset V) : (2*D)*(#(B R):ℝ) ≤ (14*(n:ℝ))^2*#R + D^2 := by
    have ht : (#(B R):ℝ)^2 ≤ (14*(n:ℝ))^2*#R := by exact_mod_cast sz R
    nlinarith [sq_nonneg ((#(B R):ℝ)-D)]
  have le := μ.mono (f := fun R => (2*D)*(#(B R):ℝ))
    (g := fun R => (14*(n:ℝ))^2*#R + D^2) point
  rw [μ.mul,μ.add,μ.mul,μ.const] at le
  have t := mul_le_mul_of_nonneg_left h (sq_nonneg (14*(n:ℝ)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*D)
  unfold D at *
  linarith

theorem randomTrees (G : Graph V) (h : μ.avg (fun R => (#R : ℝ)) ≤ a) :
    ∃ B : Finset V → Ed V, (∀ R, B R ⊆ G.E) ∧
      μ.avg (fun R => (#(B R) : ℝ)) ≤ a*n ∧
      ∀ R, ∀ r ∈ R, ∀ x, Reach G x r → Can G (B R) x r (dist G x r) := by
  choose B sub sz tr using trees G
  refine ⟨B,sub,?_,tr⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [← μ.scale]
  exact μ.mono (fun R => by exact_mod_cast sz R)

def missed (G : Graph V) (R : Finset V) := univ.filter fun x => Disjoint R (nbr G.E x)
def starsAt (G : Graph V) (R : Finset V) :=
  (missed G R).biUnion fun x => (nbr G.E x).image fun y => s(x,y)

theorem star_sub (G : Graph V) (R : Finset V) : starsAt G R ⊆ G.E := by
  intro e he
  obtain ⟨x,_,h⟩ := mem_biUnion.mp he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact mem_nbr.mp hy

theorem star_hit {R : Finset V} (e : s(x,y) ∈ G.E) (hn : s(x,y) ∉ starsAt G R) :
    ∃ r ∈ R, s(x,r) ∈ G.E := by
  have h : ¬Disjoint R (nbr G.E x) := fun hd => hn (mem_biUnion.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,hd⟩,mem_image_of_mem _ (mem_nbr.mpr e)⟩)
  obtain ⟨r,hr,t⟩ := not_disjoint_iff.mp h
  exact ⟨r,hr,mem_nbr.mp t⟩

theorem expectedStars (G : Graph V) (hd : 0 < d) :
    (bern V (reciprocal d hd)).avg (fun R => (#(starsAt G R) : ℝ)) ≤ n*d := by
  let r := reciprocal d hd
  let f := fun x R => ind (Disjoint R (nbr G.E x)) * (#(nbr G.E x) : ℝ)
  have point (R : Finset V) : (#(starsAt G R) : ℝ) ≤ ∑ x, f x R := by
    have h : #(starsAt G R) ≤ ∑ x ∈ missed G R, #(nbr G.E x) :=
      card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
    apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
    rw [Nat.cast_sum,missed,sum_filter]
    apply sum_le_sum
    intro x _
    by_cases t : Disjoint R (nbr G.E x) <;> simp [f,ind,t]
  apply ((bern V r).mono point).trans
  rw [Law.summation _ univ f]
  calc
    _ ≤ ∑ _ : V, (d:ℝ) := by
      apply sum_le_sum
      intro x _
      unfold f
      rw [Law.scale]
      change (bern V r).prob _ * _ ≤ _
      rw [avoid]
      let m := #(nbr G.E x)
      have u := power_tail r m
      have v := pow_nonneg (sub_nonneg.mpr r.hi) m
      apply le_of_mul_le_mul_right _ (show 0 < r.p from by unfold r reciprocal; simp; positivity)
      have eq : (d:ℝ)*r.p = 1 := mul_div_cancel₀ 1 (by positivity)
      rw [eq]
      change (1-r.p)^m * (m:ℝ) * r.p ≤ 1
      linarith
    _ = _ := by simp

theorem links (G : Graph V) (R : Finset V) :
    ∃ H ⊆ G.E, #H ≤ n ∧ ∀ u v, s(u,v) ∈ G.E → s(u,v) ∉ starsAt G R →
      ∃ r ∈ R, s(u,r) ∈ H := by
  let C := fun u (H : Ed V) => (∃ r ∈ R, s(u,r) ∈ G.E) → ∃ r ∈ R, s(u,r) ∈ H
  have one : ∀ u ∈ (univ : Finset V), ∃ A ⊆ G.E, #A ≤ 1 ∧ C u A := by
    intro u _
    by_cases h : ∃ r ∈ R, s(u,r) ∈ G.E
    · obtain ⟨r,hr,e⟩ := h
      exact ⟨{_},singleton_subset_iff.mpr e,by simp,fun _ => ⟨r,hr,mem_singleton_self _⟩⟩
    exact ⟨∅,empty_subset _,by simp,fun he => (h he).elim⟩
  have mono : ∀ i (A D : Ed V), A ⊆ D → C i A → C i D := by
    intro i A D sub h hi
    obtain ⟨r,hr,e⟩ := h hi
    exact ⟨r,hr,sub e⟩
  obtain ⟨H,sub,ch,hit⟩ := batch mono one
  exact ⟨H,sub,by simpa using ch,fun u _ e ne => hit u (mem_univ _) (star_hit e ne)⟩

theorem meanReciprocal (hd : 0 < d) {k : ℕ} (h : n ≤ d*k) :
    (bern V (reciprocal d hd)).avg (fun R => (#R : ℝ)) ≤ k := by
  rw [first_moment]
  change (n:ℝ)*(1/d) ≤ k
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (d:ℝ)),mul_comm]
  exact_mod_cast h

theorem random10 (G : Graph V) (hd : 0 < d) (h : n ≤ d^2) :
    ∃ O : Finset V → Ed V, (∀ R, Spans G (O R) univ (2*G.W)) ∧
      (bern V (reciprocal d hd)).avg (fun R => (#(O R) : ℝ)) ≤ 2*n*d := by
  rw [sq] at h
  obtain ⟨A,sub,sz,tree⟩ := randomTrees G (meanReciprocal hd h)
  refine ⟨fun R => starsAt G R ∪ A R,fun R => ⟨union_subset (star_sub G R) (sub R),?_⟩,?_⟩
  · rintro ⟨x,y⟩ _ reach
    obtain ⟨i,X,T,p⟩ := geodesic (starsAt G R) (G := G) (x := x) (y := y) reach
    by_cases hi : i = 0
    · subst i
      exact (p.zero.mono subset_union_left).weaken (by simp; linarith [G.nonneg])
    obtain ⟨u,v,_,_,hu,_,e,ne,_⟩ := p.first (by omega)
    obtain ⟨r,hr,er⟩ := star_hit e ne
    exact (viaTree (tree R r hr) p hu er).mono subset_union_right
  exact (Law.union_bound _ _ _ _ _ (expectedStars G hd) sz).trans (by apply le_of_eq; ring)

theorem random12 (G : Graph V) (hd : 0 < d) (h : n ≤ d^3) :
    ∃ O : Finset V → Ed V, (∀ R, Spans G (O R) univ (8*G.W)) ∧
      (bern V (reciprocal d hd)).avg (fun R => (#(O R) : ℝ)) ≤ 16*n*d := by
  let μ := bern V (reciprocal d hd)
  have mean := meanReciprocal hd (h.trans (le_of_eq (pow_succ' d 2)))
  rw [Nat.cast_pow] at mean
  obtain ⟨A,sp,sz⟩ := randomSubset G hd mean
  choose B sub cb lk using links G
  refine ⟨fun R => starsAt G R ∪ B R ∪ A R,?_,?_⟩
  · intro R
    have incl := union_subset (union_subset (star_sub G R) (sub R)) (sp R).1
    refine ⟨incl,?_⟩
    rintro ⟨x,y⟩ _ reach
    obtain ⟨_,_,_,p⟩ := geodesic (starsAt G R ∪ B R ∪ A R) (G := G) (x := x) (y := y) reach
    refine endsBridge (R := R) ?_ ⟨incl,fun i hi hr => ((sp R).2 i hi hr).mono subset_union_right⟩ p
    intro u v e ne
    obtain ⟨r,hr,er⟩ := lk R u v e (fun t => ne (mem_union_left _ (mem_union_left _ t)))
    exact ⟨r,hr,mem_union_left _ (mem_union_right _ er)⟩
  have cb' : μ.avg (fun R => (#(B R):ℝ)) ≤ n :=
    (μ.mono (g := fun _ => (n:ℝ)) (fun R => Nat.cast_le.mpr (cb R))).trans (μ.const _).le
  have le := μ.union_bound _ _ _ _ (expectedStars G hd) cb'
  apply (μ.union_bound _ _ _ _ le sz).trans
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end WA
