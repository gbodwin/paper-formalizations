import OnlineReachabilityPreservers.TwoBudgetComparison
import OnlineReachabilityPreservers.LiteralFullBridgeBudget
import OnlineReachabilityPreservers.DiagonalGrowth
import OnlineReachabilityPreservers.DiagonalMomentComparison
import OnlineReachabilityPreservers.HalfThreeUpstreamMass
import OnlineReachabilityPreservers.OutputAverageShortCleaning

/-! A uniform cutoff-three comparison across all aspect ratios. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

private theorem prime_above_root {r b : ℕ} (pr : 0 < r) (pb : 0 < b) :
    ∃ q : ℕ, Nat.Prime q ∧ b ≤ q^r ∧ q^r ≤ 2^r*b := by
  let t := Nat.nthRoot r b
  have pt : 0 < t := (Nat.le_nthRoot_iff pr.ne').mpr (by rw [one_pow]; exact pb : 1^r ≤ b)
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul t pt.ne'
  refine ⟨q,prime,(Nat.lt_pow_nthRoot_add_one pr.ne' b).le.trans (Nat.pow_le_pow_left lo _),?_⟩
  calc
    _ ≤ (2*t)^r := Nat.pow_le_pow_left hi _
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ ((Nat.le_nthRoot_iff pr.ne').mp le_rfl)

/-- Compare the smaller budget to the balanced cubic construction. -/
theorem full_three_balanced_scale (hn : 0 < n) (hp : 0 < p)
    (top : ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
      BridgeFree (Before rows) 3 → (∑ i, (rows i).length) ≤ M) :
    (min n p)^4 ≤ (64*M)^3 := by
  obtain ⟨q,prime,lo,hi⟩ := prime_above_root (by decide : 0 < 3) (lt_min hn hp)
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,ss,free,mass,_⟩ := prime_moment_full_rows q 3 (by decide)
  have cap := scaled_rectangle_mass_bound (half := false) (k := 3)
    (by decide : 0 < 8) (by decide : 0 < 8) top
    (hi.trans (Nat.mul_le_mul_left 8 (min_le_left ..)))
    (hi.trans (Nat.mul_le_mul_left 8 (min_le_right ..))) rows (fun i => (ss i).2.1)
    (free 3 (min_le_left ..))
  rw [mass] at cap
  calc
    _ ≤ (q^3)^4 := Nat.pow_le_pow_left lo _
    _ = (q^4)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left cap _

private theorem stripe_ceiling {q b m : ℕ} (pb : 0 < b) (pq : 0 < q)
    (cap : q^6 ≤ (32*(q^4/b+1))*m) : q^6 ≤ 64*m ∨ q^2*b ≤ 64*m := by
  by_cases small : q^4 ≤ b
  · left
    have d : q^4/b ≤ 1 := (Nat.div_le_div_right small).trans_eq (Nat.div_self pb)
    exact cap.trans (Nat.mul_le_mul_right _ (by omega))
  right
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^4 by positivity)
  calc
    _ = q^6*b := by ring
    _ ≤ (32*(q^4/b+1))*m*b := Nat.mul_le_mul_right _ cap
    _ = 32*((q^4/b+1)*b)*m := by ring
    _ ≤ 32*(2*q^4)*m := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self (q^4) b
      omega
    _ = _ := by ring

/-- With a the larger and b the smaller budget, the full maximum
controls the smaller of a^(6/5) and a^(2/5)b. -/
theorem full_three_quadratic_scale (hn : 0 < n) (hp : 0 < p)
    (top : ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
      BridgeFree (Before rows) 3 → (∑ i, (rows i).length) ≤ M) :
    (max n p)^6 ≤ (64*M)^5 ∨ (max n p)^2*(min n p)^5 ≤ (64*M)^5 := by
  obtain ⟨q,prime,lo,hi⟩ := prime_above_root (by decide : 0 < 5) (hn.trans_le (le_max_left n p))
  let : Fact (Nat.Prime q) := ⟨prime⟩
  let b := min n p
  have pb : 0 < b := lt_min hn hp
  have cover : q^4 ≤ (q^4/b+1)*b := (Nat.div_lt_iff_lt_mul pb).mp (Nat.lt_succ_self _ ) |>.le
  have cap : q^6 ≤ 32*(q^4/b+1)*M := by
    rcases le_total n p with h|h
    · rw [max_eq_right h] at hi
      obtain ⟨rows,_,ss,free,mass,_⟩ := quadratic_full_three_rows (ZMod q)
        (n := q^4) (p := q^5) (length := q) (degree := q^2) (by simp [ZMod.card])
      have le := scaled_rectangle_mass_bound (half := false) (k := 3)
        (Nat.succ_pos (q^4/b)) (by decide : 0 < 32) top
        (cover.trans (Nat.mul_le_mul_left _ (min_le_left n p))) hi rows (fun i => (ss i).1) free
      rwa [mass,show q^5*q = q^6 by ring] at le
    · rw [max_eq_left h] at hi
      obtain ⟨rows,_,ss,free,mass,_⟩ := quadratic_full_three_rows (ZMod q)
        (n := q^5) (p := q^4) (length := q^2) (degree := q) (by simp [ZMod.card])
      have le := scaled_rectangle_mass_bound (half := false) (k := 3)
        (by decide : 0 < 32) (Nat.succ_pos (q^4/b)) top hi
        (cover.trans (Nat.mul_le_mul_left _ (min_le_right n p))) rows (fun i => (ss i).1) free
      rwa [mass,show q^4*q^2 = q^6 by ring,mul_comm _ 32] at le
  rcases stripe_ceiling pb prime.pos cap with left|right
  · left
    exact (Nat.pow_le_pow_left lo 6).trans (by rw [show (q^5)^6 = (q^6)^5 by ring]; exact Nat.pow_le_pow_left left _)
  · right
    refine (Nat.mul_le_mul_right (b^5) (Nat.pow_le_pow_left lo 2)).trans ?_
    rw [show (q^5)^2*b^5 = (q^2*b)^5 by ring]
    exact Nat.pow_le_pow_left right _

private theorem cubic_tradeoff {a b z : ℕ} (large : a ≤ z) (small : b ≤ z)
    (cube : b^4 ≤ z^3) (quad : a^6 ≤ z^5 ∨ a^2*b^5 ≤ z^5) :
    (a*b)^10 ≤ a*z^15 ∧ (a*b)^6 ≤ b*z^9 := by
  have w : a^9*b^10 ≤ z^15 ∧ a^6*b^5 ≤ z^9 := by
    rcases quad with h|h
    · constructor
      · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        calc
          _ = (a^6)^3*(b^4)^5 := by ring
          _ ≤ (z^5)^3*(z^3)^5 := Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left cube _)
          _ = _ := by ring
      · calc
          _ = a^6*(b^4*b) := by ring
          _ ≤ z^5*(z^3*z) := Nat.mul_le_mul h (Nat.mul_le_mul cube small)
          _ = _ := by ring
    · constructor
      · calc
          _ = a^5*(a^2*b^5)^2 := by ring
          _ ≤ z^5*(z^5)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left large _) (Nat.pow_le_pow_left h _)
          _ = _ := by ring
      · calc
          _ = a^4*(a^2*b^5) := by ring
          _ ≤ z^4*z^5 := Nat.mul_le_mul (Nat.pow_le_pow_left large _) h
          _ = _ := by ring
  constructor
  · rw [show (a*b)^10 = a*(a^9*b^10) by ring]; exact Nat.mul_le_mul_left _ w.1
  · rw [show (a*b)^6 = b*(a^6*b^5) by ring]; exact Nat.mul_le_mul_left _ w.2

/-- Both bounds compare any indexed half-three input with the same
indexed full-three maximum. No aspect-ratio condition is needed. -/
theorem full_three_controls_half_three (hn : 0 < n) (hp : 0 < p)
    (top : ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
      BridgeFree (Before rows) 3 → (∑ i, (rows i).length) ≤ M)
    (dense : n ≤ M) (long : p ≤ M)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (hf : HalfBridgeFree (Before paths) 3) :
    let H := ∑ i, (paths i).length
    H^15 ≤ max n p*(704*M)^15 ∧ H^9 ≤ min n p*(704*M)^9 := by
  intro H
  have a := max_le dense long
  have b := (min_le_left n p).trans dense
  rcases half_three_mass_cubic_or_linear paths ss hf le_rfl with low|high
  · have le : H ≤ 704*M := by unfold H; omega
    exact ⟨(Nat.pow_le_pow_left le _).trans (Nat.le_mul_of_pos_left _ (hn.trans_le (le_max_left ..))),
      (Nat.pow_le_pow_left le _).trans (Nat.le_mul_of_pos_left _ (lt_min hn hp))⟩
  have trade := cubic_tradeoff (a.trans (show M ≤ 64*M by omega)) (b.trans (by omega))
    (full_three_balanced_scale hn hp top) (full_three_quadratic_scale hn hp top)
  rw [max_mul_min] at trade
  have cap : H^3 ≤ 11^3*(n*p)^2 := high.trans (Nat.mul_le_mul_right _ (by decide))
  constructor
  · calc
      _ = (H^3)^5 := by ring
      _ ≤ (11^3*(n*p)^2)^5 := Nat.pow_le_pow_left cap _
      _ = 11^15*(n*p)^10 := by ring
      _ ≤ 11^15*(max n p*(64*M)^15) := Nat.mul_le_mul_left _ trade.1
      _ = _ := by ring
  · calc
      _ = (H^3)^3 := by ring
      _ ≤ (11^3*(n*p)^2)^3 := Nat.pow_le_pow_left cap _
      _ = 11^9*(n*p)^6 := by ring
      _ ≤ 11^9*(min n p*(64*M)^9) := Nat.mul_le_mul_left _ trade.2
      _ = _ := by ring

private theorem full_three_cap_mass {L : ℕ} (full : Fin p → List (Fin n))
    (ss : ∀ i, (full i).Nodup) (free : BridgeFree (Before full) 3)
    (fit : L ≤ ∑ i, (full i).length) :
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Nodup) ∧
      BridgeFree (Before out) 3 ∧ (∑ i, (out i).length) = L := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq
    (fit.trans_eq (pieceIncidences_card ss univ).symm)
  obtain ⟨rows,simple,ok,mass⟩ := power_restrict_incidences (half := false)
    (k := 3) full ss free T sub
  obtain ⟨out,good,allowed,total⟩ := exists_disjoint_copies_with_budgets (t := 1)
    rows simple ok (by simpa using card_le_univ (T.image Prod.snd) : 1*(T.image Prod.snd).card ≤ n)
      (by simpa using card_le_univ (T.image Prod.fst) : 1*(T.image Prod.fst).card ≤ p)
  rw [one_mul,mass,card] at total
  exact ⟨out,good,allowed,total⟩

private theorem cap_transfer {a H W T : ℕ} (r : ℕ) (pa : 0 < a)
    (upper : H^r ≤ a*(704*W)^r) (keep : min H W ≤ 18*392*T) :
    H^r ≤ a*((704*(18*392))*T)^r := by
  rw [mul_assoc 704]
  rcases le_total H W with h|h
  · rw [min_eq_left h] at keep
    exact (Nat.pow_le_pow_left (keep.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 704))) r).trans
      (Nat.le_mul_of_pos_left _ pa)
  · rw [min_eq_right h] at keep
    exact upper.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 704 keep) _))

/-- A single literal full-three witness for both power inequalities.
H is the exact feasible half-three maximum and T the output mass.
The two losses are max(n,p)^(1/15) and min(n,p)^(1/9), up to one
absolute factor. The caps use the averages of the witness. -/
theorem literal_half_three_maximum_two_budget (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3) :
    ∃ half : Fin p → List (Fin n), Function.Injective half ∧
      (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        BridgeFree (Before clean) 3 ∧ listOutputAverageCaps clean ∧
        let H := ∑ i, (half i).length
        let T := ∑ i, (clean i).length
        T ≤ H ∧ H^15 ≤ max n p*((704*(18*392))*T)^15 ∧ H^9 ≤ min n p*((704*(18*392))*T)^9 := by
  obtain ⟨half,dist,rows,legal,maximal,dense,long⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp feasible
  have pCap := distinctPathCount_le_square half dist (fun i => (rows i).1) (fun i => (rows i).2)
    (by decide : 2 ≤ 3) legal
  obtain ⟨full,simple,free,top,vd,rd⟩ := localOrderExtremal_isDense n p 3 false hn hp
  have both := full_three_controls_half_three hn hp top vd rd half (fun i => (rows i).2) legal
  let H := ∑ i, (half i).length
  let W := ∑ i, (full i).length
  let L := min H W
  have vn : n ≤ L := le_min dense vd
  have rp : p ≤ L := le_min long rd
  obtain ⟨part,sp,all,total⟩ := full_three_cap_mass (L := L) full simple free (min_le_right ..)
  obtain ⟨v,hv,q,hq,clean,inj,ne,nd,ok,retain,under,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := false) (k := 3)
      (retention := 392) (by decide) hn hp vn rp pCap (by
        have result := regularization_list_output_average_short part sp false (k := 3) all le_rfl
          hn hp (vn.trans_eq total.symm) (rp.trans_eq total.symm)
        rwa [total] at result)
  exact ⟨half,dist,rows,legal,maximal,v,hv,q,hq,clean,inj,fun i => ⟨ne i,nd i⟩,
    ok,caps,under.trans (min_le_left ..),
    cap_transfer 15 (hn.trans_le (le_max_left n p)) both.1 retain,
    cap_transfer 9 (lt_min hn hp) both.2 retain⟩


private theorem ninth_root_transfer {n p H T A : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : H^9 ≤ min n p*(A*T)^9) :
    (H:ℝ) ≤ (A:ℝ) * halfFullLoss n p * (T:ℝ) := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have low : (min n p:ℕ) ≤ (halfFullLoss n p)^9 := by
    unfold halfFullLoss
    have h1 : (n:ℝ) ≤ ((n:ℝ)^(3483/25000:ℝ))^9 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1:ℝ) ≤ 3483/25000*↑(9:ℕ))
    have h2 : (p:ℝ) ≤ ((p:ℝ)^(5/37:ℝ))^9 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le p1 (by norm_num : (1:ℝ) ≤ 5/37*↑(9:ℕ))
    rcases le_total ((n:ℝ)^(3483/25000:ℝ)) ((p:ℝ)^(5/37:ℝ)) with l|r
    · rw [min_eq_left l]; exact (Nat.cast_le.mpr (min_le_left n p)).trans h1
    · rw [min_eq_right r]; exact (Nat.cast_le.mpr (min_le_right n p)).trans h2
  have pos : 0 ≤ halfFullLoss n p := by unfold halfFullLoss; positivity
  apply le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) (by positivity)
  calc
    _ ≤ ((min n p:ℕ):ℝ)*((A:ℝ)*T)^9 := by exact_mod_cast h
    _ ≤ (halfFullLoss n p)^9*((A:ℝ)*T)^9 := mul_le_mul_of_nonneg_right low (by positivity)
    _ = _ := by rw [← mul_pow,mul_left_comm,← mul_assoc]

/-- Uniform in the cutoff and both positive budgets. The half benchmark
uses literal nonempty distinct paths and the last-arc ordering. -/
theorem literal_half_maximum_uniform_comparison :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 0 < n → 0 < p → 2 ≤ k →
      (∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
        (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) k) →
      ∃ half : Fin p → List (Fin n), Function.Injective half ∧
        (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) k ∧
        (∀ other : Fin p → List (Fin n), Function.Injective other →
          (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
          (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
          BridgeFree (Before clean) k ∧ listOutputAverageCaps clean ∧
          (∑ i, (clean i).length) ≤ (∑ i, (half i).length) ∧
          ((∑ i, (half i).length : ℕ):ℝ) ≤ C*halfFullLoss n p*((∑ i, (clean i).length : ℕ):ℝ) := by
  obtain ⟨K,hK,large⟩ := literal_half_maximum_two_budget
  let C := max K (704*(18*392):ℝ)
  refine ⟨C,hK.trans (le_max_left ..),?_⟩
  intro n p k hn hp two feasible
  have weaken {D : ℝ} {H T : ℕ} (le : D ≤ C)
      (bound : (H:ℝ) ≤ D*halfFullLoss n p*(T:ℝ)) :
      (H:ℝ) ≤ C*halfFullLoss n p*(T:ℝ) :=
    bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le
      (by unfold halfFullLoss; positivity)) (Nat.cast_nonneg _))
  by_cases four : 4 ≤ k
  · obtain ⟨h,d,s,f,t,v,hv,q,hq,out,i,g,a,c,l,u⟩ := large hn hp four feasible
    exact ⟨h,d,s,f,t,v,hv,q,hq,out,i,g,fun j _ => a j,c,l,weaken (le_max_left ..) u⟩
  by_cases three : k = 3
  · subst k
    obtain ⟨h,d,s,f,t,v,hv,q,hq,out,i,g,a,c,l,_,u⟩ :=
      literal_half_three_maximum_two_budget hn hp feasible
    exact ⟨h,d,s,f,t,v,hv,q,hq,out,i,g,a,c,l,
      weaken (by unfold C; norm_num) (ninth_root_transfer hn hp u)⟩
  have eq : k = 2 := by omega
  subst k
  obtain ⟨h,d,s,f,t,dense,_⟩ := localOrderDistinctExtremal_isDense (k := 2) true hp feasible
  have full := (halfBridgeFree_iff_full_of_le_two h le_rfl).mp f
  obtain ⟨v,hv,q,hq,out,i,ne,ss,a,u,l,c⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := false) (k := 2) (retention := 392) h d (fun i => (s i).1)
      (fun i => (s i).2) full le_rfl hn hp dense
      (fun long => regularization_list_output_average_short h (fun i => (s i).2)
        false full (by decide : 2 ≤ 3) hn hp dense long)
  have bound := (Nat.pow_le_pow_left u 9).trans (Nat.le_mul_of_pos_left _ (lt_min hn hp))
  exact ⟨h,d,s,f,t,v,hv,q,hq,out,i,fun j => ⟨ne j,ss j⟩,a,c,l,
    weaken (by unfold C; exact le_trans (by norm_num) (le_max_right K (704*(18*392):ℝ))) (ninth_root_transfer hn hp bound)⟩

end OnlineReachabilityPreservers
