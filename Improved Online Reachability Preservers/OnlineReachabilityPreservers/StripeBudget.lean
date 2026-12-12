import OnlineReachabilityPreservers.BalancedRegularization
import OnlineReachabilityPreservers.PowerProjection
import OnlineReachabilityPreservers.FrozenCappedSubrowMargin
import OnlineReachabilityPreservers.FrozenLengthCappedPaths

/-! Single-scale tests for regularization at the original averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p k M q B D : ℕ} {half : Bool}

/-- One test on small supports bounds the entire clipping loss, even when
there are more overfull labels than the test budget. -/
theorem stripe_budget_excess {E : Type*} (S : Finset E) (f : E → Fin n)
    (mass : S.card = M) (pos : 0 < q) (fit : (M-B)*B ≤ D*q*M)
    (bound : ∀ U ⊆ S, (U.image f).card ≤ q → U.card ≤ B) :
    (∑ i, (projectionFiberCard S f i-D)) ≤ B := by
  classical
  let A := univ.filter fun i => D < projectionFiberCard S f i
  let T := S.filter fun x => f x ∈ A
  have eq : (∑ i, (projectionFiberCard S f i-D))+D*A.card = T.card := by
    rw [← sum_filter_of_ne (p := fun i => D < projectionFiberCard S f i)
      (fun i _ hi => lt_of_not_ge fun h => hi (Nat.sub_eq_zero_of_le h))]
    change (∑ i ∈ A, (projectionFiberCard S f i-D))+D*A.card = T.card
    rw [mul_comm D,← smul_eq_mul,← sum_const,← sum_add_distrib]
    calc
      _ = ∑ i ∈ A, projectionFiberCard S f i :=
        sum_congr rfl fun _ h => Nat.sub_add_cancel (mem_filter.mp h).2.le
      _ = T.card := by unfold projectionFiberCard; rw [sum_card_fiberwise_eq_card_filter]
  have sub : T ⊆ S := filter_subset _ _
  have small : T.card ≤ M := (card_le_card sub).trans mass.le
  by_cases h : A.card ≤ q
  · have img : T.image f ⊆ A := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hx).2
    have := bound T sub ((card_le_card img).trans h)
    omega
  obtain ⟨C,_,cq,keep⟩ := trim_weights_ratio A (projectionFiberCard S f)
    (le_of_not_ge h) (n := q) (mul_comm q A.card).le
  let U := S.filter fun x => f x ∈ C
  have img : U.image f ⊆ C := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  have u := bound U (filter_subset _ _) ((card_le_card img).trans cq)
  unfold projectionFiberCard at keep
  rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at keep
  have top : q*T.card ≤ A.card*B := keep.trans (Nat.mul_le_mul_left _ u)
  by_cases big : M ≤ B
  · omega
  have key : (M-B)*T.card ≤ D*A.card*M := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (M-B)*(q*T.card) := by ring
      _ ≤ (M-B)*(A.card*B) := Nat.mul_le_mul_left _ top
      _ = (M-B)*B*A.card := by ring
      _ ≤ D*q*M*A.card := Nat.mul_le_mul_right _ fit
      _ = _ := by ring
  rw [Nat.sub_mul] at key
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M by omega)
  have le : M*T.card ≤ B*T.card+D*A.card*M := by omega
  linarith [Nat.mul_le_mul_left B small,congrArg (· * M) eq]

/-- A smaller rectangle is tested against all simple families in the same mode. -/
def StripeBudget (half : Bool) (k n p B : ℕ) : Prop :=
  ∀ v ≤ n, ∀ r ≤ p, ∀ rows : Fin r → List (Fin v), (∀ i, (rows i).Nodup) →
    localOrderAdmissible half k rows → (∑ i, (rows i).length) ≤ B

theorem stripe_length_bound (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (mass : (∑ i, (paths i).length) = M) (pos : 0 < q)
    (fit : (M-B)*B ≤ D*q*M) (test : StripeBudget half k n q B) :
    listLengthExcess paths D ≤ B := by
  have key := stripe_budget_excess (pieceIncidences paths univ) Prod.fst
    ((pieceIncidences_card simple univ).trans mass) pos fit
  suffices h : (∑ i, (projectionFiberCard (pieceIncidences paths univ) Prod.fst i-D)) ≤ B by
    simpa only [listLengthExcess,projectionFiberCard_row,List.toFinset_card_of_nodup (simple _)] using h
  apply key
  intro U sub small
  obtain ⟨rows,ss,ok,total⟩ := power_restrict_incidences paths simple allowed U sub
  rw [← total]
  exact test _ (by simpa using card_le_univ (U.image Prod.snd)) _ small rows ss ok

theorem stripe_degree_bound (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (mass : (∑ i, (paths i).length) = M) (pos : 0 < q)
    (fit : (M-B)*B ≤ D*q*M) (test : StripeBudget half k q p B) :
    listDegreeExcess paths D ≤ B := by
  have key := stripe_budget_excess (pieceIncidences paths univ) Prod.snd
    ((pieceIncidences_card simple univ).trans mass) pos fit
  suffices h : (∑ i, (projectionFiberCard (pieceIncidences paths univ) Prod.snd i-D)) ≤ B by
    simpa only [listDegreeExcess,projectionFiberCard_vertex] using h
  apply key
  intro U sub small
  obtain ⟨rows,ss,ok,total⟩ := power_restrict_incidences paths simple allowed U sub
  rw [← total]
  exact test _ small _ (by simpa using card_le_univ (U.image Prod.fst)) rows ss ok

private theorem stripe_fit {a b N : ℕ} (ha : 2*a ≤ b) (hb : 0 < b)
    (width : a*(b-a)*M ≤ b^2*(4*M/N)*q) :
    (M-a*M/b)*(a*M/b) ≤ (4*M/N)*q*M := by
  let z := a*M/b
  have le : b*z ≤ a*M := Nat.mul_div_le _ _
  have low : z ≤ M := Nat.le_of_mul_le_mul_left
    (le.trans (Nat.mul_le_mul_right _ (by omega))) hb
  have ab : a ≤ b := by omega
  change (M-z)*z ≤ _
  generalize 4*M/N = L at *
  zify [ab,low] at ha hb width le ⊢
  have sumle : (b:ℤ)*z+a*M ≤ b*M := by linarith [mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg M)]
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℤ)^2 by positivity)
  linarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr sumle),
    mul_le_mul_of_nonneg_right width (Int.natCast_nonneg M)]

private theorem stripe_quarter {N : ℕ} (pos : 0 < N) (large : N ≤ M) :
    (M-1*M/4)*(1*M/4) ≤ (4*M/N)*((N+15)/16)*M := by
  apply stripe_fit (by decide) (by decide)
  have floor := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (4*M/N))
  have sz : N ≤ 16*((N+15)/16) := by omega
  linarith [Nat.mul_le_mul_left (4*M/N) sz]

/-- Two independent smaller rectangles suffice. The two allowed losses can
be chosen asymmetrically and the comparison budgets need not be equal. -/
theorem stripe_frozen_of_tests {u v A : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (mass : (∑ i, (paths i).length) = M) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M) (hu : 0 < u) (hv : 0 < v)
    (fitp : (M-A)*A ≤ (4*M/p)*u*M) (fitn : (M-B)*B ≤ (4*M/n)*v*M)
    (loss : 2*(A+B) ≤ M)
    (row : StripeBudget half k n u A) (col : StripeBudget half k v p B) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  subst M
  apply regularization_list_frozen_of_sequential_clipping_half_mass paths simple allowed hn hp dense long
  intro M L D
  have rows : listLengthExcess paths L ≤ A := stripe_length_bound paths simple allowed rfl hu fitp row
  have cols : listDegreeExcess paths D ≤ B := stripe_degree_bound paths simple allowed rfl hv fitn col
  have degreeMonotone : listDegreeExcess (fun i => (paths i).take L) D ≤ listDegreeExcess paths D := by
    unfold listDegreeExcess
    apply sum_le_sum
    intro v _
    apply Nat.sub_le_sub_right _ D
    apply card_le_card
    intro i on
    simp only [mem_occurrences,List.mem_toFinset] at *
    exact List.mem_of_mem_take on
  omega

theorem stripe_frozen_sixteenth (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (mass : (∑ i, (paths i).length) = M) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : p ≤ M)
    (row : StripeBudget half k n ((p+15)/16) (M/4))
    (col : StripeBudget half k ((n+15)/16) p (M/4)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact stripe_frozen_of_tests paths simple allowed mass hn hp dense long (by omega) (by omega)
    (by simpa only [one_mul] using stripe_quarter hp long)
    (by simpa only [one_mul] using stripe_quarter hn dense) (by omega) row col

/-- Full exclusion through any cutoff needs only the smaller row budget. -/
theorem stripe_frozen_full (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (mass : (∑ i, (paths i).length) = M) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : 64*p ≤ M)
    (row : StripeBudget false k n ((p+15)/16) (7*M/15)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have width : 7*(15-7)*M ≤ 15^2*(4*M/p)*((p+15)/16) := by
    have floor := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (4*M/p))
    have sz : p ≤ 16*((p+15)/16) := by omega
    linarith [Nat.mul_le_mul_left (4*M/p) sz]
  have h := stripe_length_bound paths simple allowed mass (by omega)
    (stripe_fit (by decide) (by decide) width) row
  subst M
  apply regularization_list_frozen_of_small_length_excess paths simple allowed (by simp) hn hp dense (by omega)
  dsimp
  omega

end OnlineReachabilityPreservers
