import WeightedAdditive.Channels
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V] {q k : ℕ} {P : Finset (V × V)}
local notation "n" => Fintype.card V

theorem scaledHit (hn : 0 < n) (big : n ≤ k*((j+1)*d))
    (T : Finset V) (hT : (j+1)*d ≤ 6*#T) : 1 ≤ 6*#T*(rate k n).p :=
  sufficient hn (big.trans ((Nat.mul_le_mul_left k hT).trans (by apply le_of_eq; ring)))

theorem random7 (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^3) :
    ∃ O, Trial (bern V (rate q n)) O G P (3*n*q) (2*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G q
  have s := scale (m := n) (q := q^2) (k := q) (d := q) (by positivity) (by ring)
  obtain ⟨A,sa,ca,hit⟩ := randomLong hl hn s
  obtain ⟨B,sb,cb,buy⟩ := constrained G F P (n/q^2)
  have b := cb.trans (price (d := q) (hp.trans (by apply le_of_eq; ring)))
  refine ⟨fun R => F ∪ B ∪ A R,⟨fun R => union_subset (union_subset hl.1 sb) (sa R),?_,?_⟩⟩
  · have w := (bern V (rate q n)).union_bound (fun _ => F ∪ B) A _ _
      ((Law.const _ (#(F ∪ B):ℝ)).le) ca
    apply w.trans
    have le := (card_union_le F B).trans (Nat.add_le_add sf b)
    have t := Nat.cast_le (α := ℝ) |>.mpr le
    push_cast at t ⊢
    linarith
  intro p h
  by_cases short : Ready G F (n/q^2) p
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun _ _ => ((buy p h _ short).mono subset_union_left).weaken (by linarith [G.nonneg])
  apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1/7)
  exact (hit p short).trans (Law.prob_mono _ (fun _ w => w.mono subset_union_right le_rfl))

theorem random9 (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^4) :
    ∃ O, Trial (bern V (rate (q^2) n)) O G P (17*n*q) (8*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G q
  have s := scale (m := n) (q := q^3) (k := q^2) (d := q) (by positivity) (by ring)
  have h := mean_le (V := V) (q^2) hn
  rw [first_moment,Nat.cast_pow] at h
  obtain ⟨O,sub,sz,hit⟩ := randomEnds hl P (scaledHit hn s)
    (randomSupplyEight G F (3*n) _ hq h) (by linarith [G.nonneg])
  refine ⟨O,⟨sub,sz.trans ?_,?_⟩⟩
  · have b := price (q := q^3) (m := n) (d := q) (hp.trans (by apply le_of_eq; ring))
    have le : #F + #P*(2*(n/q^3)) ≤ 3*n*q := by
      rw [show #P*(2*(n/q^3)) = 2*(#P*(n/q^3)) by ring,mul_assoc 3]
      omega
    have t := Nat.cast_le (α := ℝ) |>.mpr le
    push_cast at t ⊢
    linarith
  intro p hp
  by_cases reach : Reach G p.1 p.2
  swap
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact fun _ hr => (reach hr).elim
  obtain ⟨i,A,Z,path⟩ := geodesic F reach
  have c := (theorem5 hl path (tight_dist G _ _)).trans
    (Nat.mul_le_mul_left 3 (card_le_univ _))
  have hi := (Nat.le_mul_of_pos_right i hq).trans c
  rw [show 8*G.W = 4*G.W + 4*G.W by ring]
  exact hit p hp ⟨_,hi,_,_,path⟩

theorem randomFour (G : Graph V) (hn : 0 < n) (hq : 0 < q)
    (hP : #P*j ≤ n*q^2) (r : Rate) (mean : n*r.p ≤ ((q^3:ℕ):ℝ))
    (hit : ∀ T : Finset V, (j+1)*q^2 ≤ 6*#T → 1 ≤ 6*#T*r.p) :
    ∃ O, Trial ((bern V (rate (q^2) n)).independent (bern V r)) O G P (6*n*q^2) (4*G.W) := by
  obtain ⟨F,hl,sf⟩ := init G (q^2)
  have s := scale (m := n) (q := q^4) (k := q^2) (d := q^2) (by positivity) (by ring)
  obtain ⟨A,sa,ca,long⟩ := randomLong hl hn s
  obtain ⟨B,sb,cb,short⟩ := randomEnds hl P hit
    (randomSupplyFour G F (n/q^4) r mean) le_rfl
  let μ := bern V (rate (q^2) n)
  let ν := bern V r
  refine ⟨fun z => A z.1 ∪ B z.2,⟨fun z => union_subset (sa z.1) (sb z.2),?_,?_⟩⟩
  · have le := (μ.independent ν).union_bound (fun z => A z.1) (fun z => B z.2) _ _
      ((μ.left ν (fun R => (#(A R):ℝ))).le.trans ca)
      ((μ.right ν (fun R => (#(B R):ℝ))).le.trans cb)
    apply le.trans
    have hq' : q^3 ≤ (q^3)^2 := Nat.le_self_pow (by decide) _
    have mid : (q^3 + (q^3)^2)*(n/q^4) ≤ 2*(n*q^2) := by
      calc
        _ ≤ ((q^3)^2 + (q^3)^2)*(n/q^4) := Nat.mul_le_mul_right _ (by omega)
        _ = 2*((q^4*(n/q^4))*q^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_div_le ..))
    have first : #F + #P*(2*j) ≤ 3*(n*q^2) := by
      rw [show #P*(2*j)=2*(#P*j) by ring]
      omega
    have a := Nat.cast_le (α := ℝ) |>.mpr mid
    have b := Nat.cast_le (α := ℝ) |>.mpr first
    push_cast at a b ⊢
    linarith
  intro p hp
  by_cases ready : Ready G F (n/q^4) p
  · have w := short p hp ready
    rw [add_zero] at w
    apply w.trans
    unfold Law.prob
    rw [← μ.right ν]
    exact Law.mono _ (fun z => ind_mono (fun t => OK.mono t subset_union_right le_rfl))
  apply le_trans (by norm_num : (1:ℝ)/49 ≤ 1/7)
  apply (long p ready).trans
  unfold Law.prob
  rw [← μ.left ν]
  exact Law.mono _ (fun z => ind_mono (fun t => OK.mono t subset_union_left
    (by linarith [G.nonneg])))

theorem random8 (G : Graph V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^7) :
    ∃ O, Trial ((bern V (rate (q^2) n)).independent (bern V (rate (q^3) n))) O G P
      (6*n*q^2) (4*G.W) := by
  have m := mean_le (V := V) (q^3) hn
  rw [first_moment] at m
  exact randomFour G hn hq (j := n/q^5) (price (hp.trans (by apply le_of_eq; ring))) _ m
    (scaledHit hn (scale (by positivity) (by ring)))

theorem random11 (G : Graph V) (hn : 0 < n) (hq : 0 < q) (h : n ≤ q^5)
    (P : Finset (V × V)) :
    ∃ O, Trial ((bern V (rate (q^2) n)).independent
        (bern V (reciprocal (q^2) (Nat.pow_pos hq)))) O G P (6*n*q^2) (4*G.W) := by
  have m := meanReciprocal (d := q^2) (Nat.pow_pos hq) (k := q^3) (h.trans (by apply le_of_eq; ring))
  rw [first_moment] at m
  refine randomFour G hn hq (j := 0) (by simp) _ m ?_
  intro T ht
  change 1 ≤ 6*(#T:ℝ)*(1/((q^2:ℕ):ℝ))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < ((q^2:ℕ):ℝ)),one_mul]
  simp only [zero_add,one_mul] at ht
  exact_mod_cast ht

end WA
