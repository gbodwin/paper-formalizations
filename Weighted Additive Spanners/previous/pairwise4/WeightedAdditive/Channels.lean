import WeightedAdditive.RandomStars
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V] {k L q : ℕ} {P : Finset (V × V)}
local notation "n" => Fintype.card V

theorem randomLong (hl : Light G F d) (hn : 0 < n) (big : n ≤ k*((L+1)*d)) :
    ∃ A : Finset V → Ed V, (∀ R, A R ⊆ G.E) ∧
      (bern V (rate k n)).avg (fun R => (#(A R):ℝ)) ≤ k*n ∧
      ∀ p : V × V, ¬ Ready G F L p →
      1/7 ≤ (bern V (rate k n)).prob (fun R => OK G (A R) (2*G.W) p) := by
  obtain ⟨A,sub,sz,tr⟩ := randomTrees G (mean_le k hn)
  refine ⟨A,sub,sz,?_⟩
  rintro ⟨x,y⟩ h
  by_cases hc : Reach G x y
  swap
  · refine le_trans (by norm_num : (1:ℝ)/7 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun _ hr => (hc hr).elim
  obtain ⟨i,D,T,q⟩ := geodesic F hc
  have hi : L+1 ≤ i := Nat.lt_of_not_ge (fun le => h ⟨_,le,_,_,q⟩)
  have count := (Nat.mul_le_mul_right d hi).trans (theorem5 hl q (tight_dist G x y))
  have hle : n ≤ 6*k*#(around F T) := by
    apply (big.trans (Nat.mul_le_mul_left k count)).trans
    rw [show k*(3*#(around F T)) = 3*(k*#(around F T)) by ring,mul_assoc]
    omega
  apply (good_hit _ (T := around F T) (sufficient hn hle)).trans
  apply Law.prob_mono
  intro R hit
  obtain ⟨r,hr,he⟩ := not_disjoint_iff.mp hit
  obtain ⟨v,hv,e⟩ := mem_around.mp he
  exact fun _ => viaTree (tr R r hr) q hv (hl.1 e)

def RandomSupply (G : Graph V) (F : Ed V) (L : ℕ) (r : Rate) (cost c : ℝ) :=
  ∃ H : Finset V → Ed V, (∀ R, H R ⊆ G.E) ∧
    (bern V r).avg (fun R => (#(H R) : ℝ)) ≤ cost ∧
    ∀ R, ∀ u ∈ R, ∀ v ∈ R, ∀ a, Feasible G F u v L a → Can G (F ∪ H R) u v (a+c)

theorem randomSupplyFour (G : Graph V) (F : Ed V) (L : ℕ) (r : Rate)
    (mean : n*r.p ≤ (k:ℝ)) :
    RandomSupply G F L r (((k:ℝ) + (k:ℝ)^2)*L) 0 := by
  choose A sub sz buy using fun R : Finset V => constrained G F (R ×ˢ R) L
  refine ⟨A,sub,?_,?_⟩
  · have le := (second_moment (V := V) r).trans
      (add_le_add mean (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) r.lo) mean 2))
    apply le_trans _ (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
    rw [← Law.scale]
    apply Law.mono
    intro R
    have w := sz R
    rw [card_product,← sq] at w
    exact_mod_cast w
  intro R u hu v hv a h
  rw [add_zero]
  exact buy R (u,v) (mem_product.mpr ⟨hu,hv⟩) _ h

theorem randomSupplyEight (G : Graph V) (F : Ed V) (L : ℕ) (r : Rate) (hq : 0 < q)
    (mean : n*r.p ≤ (q:ℝ)^2) :
    RandomSupply G F L r (14*n*q) (4*G.W) := by
  have m := (first_moment (V := V) r).le.trans mean
  obtain ⟨H,sp,sz⟩ := randomSubset G hq m
  refine ⟨H,fun R => (sp R).1,sz,?_⟩
  rintro R u hu v hv a ⟨_,_,_,_,p⟩
  have w : Can G (H R) u v (dist G u v + 4*G.W) :=
    (sp R).2 (u,v) (mem_product.mpr ⟨hu,hv⟩) ⟨_,p.use p.sub⟩
  exact (w.mono subset_union_right).weaken (by linarith [p.lower])

omit [Fintype V] in
def EndPlan (G : Graph V) (F B : Ed V) (x y : V) (d j L : ℕ) (N M : Finset V) :=
  (Feasible G F x y L (dist G x y) →
    Can G (F ∪ B) x y (dist G x y) ∨
    ((j+1)*d ≤ 6*#N ∧ (j+1)*d ≤ 6*#M ∧ ∀ r ∈ N, ∀ s ∈ M, ∃ t w b, Can G (F ∪ B) x r t ∧ Can G (F ∪ B) y s w ∧
      Feasible G F r s L b ∧ t+w+b ≤ dist G x y + 4*G.W))

theorem endPlan (hl : Light G F d) (x y : V) (L : ℕ) (j : ℕ) :
    ∃ B ⊆ G.E, #B ≤ 2*j ∧ ∃ N M, EndPlan G F B x y d j L N M := by
  by_cases h : Feasible G F x y L (dist G x y)
  · obtain ⟨i,hi,A,Z,p⟩ := h
    by_cases small : i ≤ 2*j
    · refine ⟨A \ F,sdiff_subset.trans p.sub,p.cost.trans small,∅,∅,
        fun _ => .inl (p.use ?_)⟩
      intro e he
      by_cases h : e ∈ F
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
    have ht := tight_dist G x y
    obtain ⟨u,b,c,m,D,E,_,_,l,q,eq,ei,N,hN,left⟩ := side hl p ht (j := j) (by omega)
    rw [eq] at ht
    have rev : Tight G y u c := fun _ w => (ht.parts l q).2 _ w.rev
    obtain ⟨v,f,g,o,I,J,_,_,r,t,ec,em,M,hM,s⟩ := side hl q.rev rev (j := j) (by omega)
    let B := (D ∪ I) \ F
    have cb : #B ≤ 2*j := by
      unfold B
      rw [union_sdiff_distrib]
      exact (card_union_le ..).trans (by have := l.cost; have := r.cost; omega)
    refine ⟨B,sdiff_subset.trans (union_subset l.sub r.sub),cb,N,M,
      fun _ => .inr ⟨hN,hM,?_⟩⟩
    intro a ha b' hb
    obtain ⟨t₁,w₁,h₁,p₁,le₁⟩ := left a ha
    obtain ⟨t₂,w₂,h₂,p₂,le₂⟩ := s b' hb
    have sub : D ∪ I ⊆ F ∪ B := by
      intro e he
      by_cases h : e ∈ F
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
    have mid : Feasible G F u v o g := ⟨_,le_rfl,_,_,t.rev⟩
    exact ⟨_,_,_,h₁.mono (union_subset subset_union_left (subset_union_left.trans sub)),
      h₂.mono (union_subset subset_union_left (subset_union_right.trans sub)),
      ((p₁.add mid).add p₂.rev).relax (by omega),by linarith⟩
  exact ⟨∅,empty_subset _,by simp,∅,∅,fun z => (h z).elim⟩

theorem randomEnds (hl : Light G F d) (P : Finset (V × V))
    {r : Rate} (hit : ∀ T : Finset V, (j+1)*d ≤ 6*#T → 1 ≤ 6*#T*r.p)
    (sup : RandomSupply G F L r a c) (hc : 0 ≤ c) :
    ∃ O : Finset V → Ed V, (∀ R, O R ⊆ G.E) ∧
      (bern V r).avg (fun R => (#(O R):ℝ)) ≤ ((#F + #P*(2*j) : ℕ) : ℝ) + a ∧
      ∀ p ∈ P, Ready G F L p →
      1/49 ≤ (bern V r).prob (fun R => OK G (O R) (4*G.W + c) p) := by
  choose B sub sz N M pl using fun p : V × V => endPlan hl p.1 p.2 L j
  obtain ⟨A,sa,ca,buy⟩ := sup
  let D := P.biUnion B
  have sd : D ⊆ G.E := biUnion_subset.mpr (fun p _ => sub p)
  have cd : #D ≤ #P*(2*j) := card_biUnion_le.trans
    (by simpa using sum_le_card_nsmul P (fun p => #(B p)) (2*j) (fun p _ => sz p))
  have le := (card_union_le F D).trans (Nat.add_le_add_left cd _)
  refine ⟨fun R => F ∪ D ∪ A R,fun R => union_subset (union_subset hl.1 sd) (sa R),?_,?_⟩
  · apply (bern V r).union_bound (fun _ => F ∪ D) A _ _ _ ca
    rw [Law.const]
    exact Nat.cast_le.mpr le
  intro p hp ready
  have incl (R : Finset V) : F ∪ B p ⊆ F ∪ D ∪ A R :=
    (union_subset_union Subset.rfl (subset_biUnion_of_mem B hp)).trans subset_union_left
  rcases pl p ready with h|⟨sn,sm,h⟩
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun R _ => (h.mono (incl R)).weaken (by linarith [G.nonneg])
  apply (good_both r (U := N p) (T := M p) (hit _ sn) (hit _ sm)).trans
  apply Law.prob_mono
  rintro R ⟨hn,hm⟩ _
  obtain ⟨u,hu,hN⟩ := not_disjoint_iff.mp hn
  obtain ⟨v,hv,hM⟩ := not_disjoint_iff.mp hm
  obtain ⟨_,_,_,l,q,f,le⟩ := h u hN v hM
  have mid := buy R u hu v hv _ f
  have path := ((l.mono (incl R)).add (mid.mono (union_subset_union subset_union_left Subset.rfl))).add
    (q.mono (incl R)).rev
  exact path.weaken (by linarith)

end WA
