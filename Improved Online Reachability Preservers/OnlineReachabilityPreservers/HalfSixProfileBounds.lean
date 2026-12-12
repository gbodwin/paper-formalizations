import OnlineReachabilityPreservers.HalfSixProfile
import OnlineReachabilityPreservers.HalfSixCubicLog

/-! Read length, support and cubic bounds from a single half-six profile. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M K D : ℕ}

/-- The argument is a bound on the number of binary levels minus one. -/
def halfSixLevelLoss (j : ℕ) := 768000*((16000*(Nat.sqrt j + 1))*(4*32100))

theorem halfSixLevelLoss_mono : Monotone halfSixLevelLoss := by
  intro x y le
  unfold halfSixLevelLoss
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt le))))

/-- The same output pays for every row subset, including subsets on
which the best upper length cap cuts off parts of the longest rows. -/
theorem HalfSixProfile.subset (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (S : Finset (Fin p)) (D : ℕ) :
    let A := min M (∑ i ∈ S, min D (rows i).length)
    A ≤ halfSixSqrtLoss D S.card A * K := by
  let e := S.orderEmbOfFin rfl
  have ok : HalfBridgeFree (Before (rows ∘ e)) 6 := by
    intro k hk b early
    exact free hk (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  have eq : (∑ i ∈ S, min D (rows i).length) = ∑ i, min D (rows (e i)).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  rw [eq]
  exact profile n le_rfl _ (by simpa using card_le_univ S) _ (fun i => ss _) ok D

private theorem ratio_floor {q A : ℕ} (pos : 0 < A) (D : ℕ) :
    D/(A/q) ≤ 2*q*D/A := by
  by_cases low : A/q = 0
  · simp [low]
  have pq : 0 < q := Nat.pos_of_ne_zero fun e => low (by simp [e])
  have high : A ≤ 2*q*(A/q) := by
    have := Nat.mod_add_div A q
    have := Nat.mod_lt A pq
    have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero low)
    rw [mul_assoc]
    omega
  apply (Nat.le_div_iff_mul_le pos).mpr
  calc
    _ ≤ D/(A/q)*(2*q*(A/q)) := Nat.mul_le_mul_left _ high
    _ = 2*q*(D/(A/q)*(A/q)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

/-- When a capped group has at most B times its mass in total slots,
the loss depends only on B. -/
theorem HalfSixProfile.occupancy (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (S : Finset (Fin p)) (D B : ℕ) :
    let A := min M (∑ i ∈ S, min D (rows i).length)
    S.card * D ≤ B*A → A ≤ halfSixLevelLoss (Nat.log 2 (2*B)) * K := by
  intro A fit
  by_cases empty : A = 0
  · exact empty.trans_le (Nat.zero_le _)
  have pos := Nat.pos_of_ne_zero empty
  have small : D/(A/S.card) ≤ 2*B := by
    refine (ratio_floor pos D).trans ?_
    apply Nat.div_le_of_le_mul
    rw [mul_assoc,mul_comm A,mul_assoc]
    exact Nat.mul_le_mul_left _ fit
  exact (profile.subset rows ss free S D).trans
    (Nat.mul_le_mul_right _ (halfSixLevelLoss_mono (Nat.log_mono_right small)))

/-- A set of long rows can certify a wider group's occupancy. Taking
the first u and first v rows by length as T and S costs only a
square-root logarithm in the rank ratio v/u. No reordering is needed. -/
theorem HalfSixProfile.rank_window (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (upper : (∑ i, (rows i).length) ≤ M)
    {T S : Finset (Fin p)} (inc : T ⊆ S) (long : ∀ i ∈ T, D ≤ (rows i).length)
    (short : ∀ i ∈ S \ T, (rows i).length ≤ D) {B : ℕ} (fit : S.card ≤ B*T.card) :
    T.card*D + (∑ i ∈ S \ T, (rows i).length) ≤ halfSixLevelLoss (Nat.log 2 (2*B)) * K := by
  have total : min M (∑ i ∈ S, min D (rows i).length) =
      T.card*D + ∑ i ∈ S \ T, (rows i).length := by
    rw [min_eq_right ((sum_le_sum (fun i _ => min_le_right D (rows i).length)).trans
      ((sum_le_sum_of_subset (subset_univ S)).trans upper))]
    rw [← sum_sdiff inc,add_comm]
    congr 1
    · rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => min_eq_left (long i hi)
    exact sum_congr rfl fun i hi => min_eq_right (short i hi)
  have bound := profile.occupancy rows ss free S D B
  dsimp only at bound
  rw [total] at bound
  apply bound
  refine (Nat.mul_le_mul_right _ fit).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)


/-- If no set of fewer than p/B rows carries over half the input
then the loss is at most twice the level loss at log₂(4B). -/
theorem HalfSixProfile.spread (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (total : (∑ i, (rows i).length) = M)
    (hp : 0 < p) {B : ℕ}
    (spread : ∀ S : Finset (Fin p), S.card*B < p → 2*(∑ i ∈ S, (rows i).length) ≤ M) :
    M ≤ 2 * halfSixLevelLoss (Nat.log 2 (4*B)) * K := by
  let D := B*M/p
  let S := univ.filter fun i => D < (rows i).length
  let W := ∑ i ∈ S, (rows i).length
  have little : 2*W ≤ M := by
    by_cases active : S.Nonempty
    · apply spread S
      apply Nat.lt_of_mul_lt_mul_right (a := M)
      calc
        S.card*B*M = ∑ _i ∈ S, B*M := by rw [sum_const,smul_eq_mul,mul_assoc]
        _ < ∑ i ∈ S, p*(rows i).length := by
          apply sum_lt_sum_of_nonempty active
          intro i hi
          rw [mul_comm p]
          exact (Nat.div_lt_iff_lt_mul hp).mp (mem_filter.mp hi).2
        _ ≤ p*M := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _) |>.trans_eq total)
    · simp [W,not_nonempty_iff_eq_empty.mp active]
  let A := min M (∑ i, min D (rows i).length)
  have room : M ≤ W + ∑ i, min D (rows i).length := by
    unfold W S
    rw [sum_filter,← sum_add_distrib]
    refine total.ge.trans (sum_le_sum ?_)
    intro i _
    split
    · exact Nat.le_add_right ..
    · rename_i e; rw [min_eq_right (le_of_not_gt e),zero_add]
  have half : M ≤ 2*A := by unfold A; omega
  have slots : (univ : Finset (Fin p)).card*D ≤ (2*B)*A := by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.mul_div_le _ _).trans ((Nat.mul_le_mul_left B half).trans_eq (by ring))
  have bound := profile.occupancy rows ss free univ D (2*B) slots
  rw [show 2*(2*B) = 4*B by omega] at bound
  rw [mul_assoc]
  exact half.trans (Nat.mul_le_mul_left 2 bound)

/-- A cubic density ratio suffices to certify the required spread.
Adding one to the integer square root gives a strict upper bound. -/
theorem HalfSixProfile.cubic (profile : HalfSixProfile n p M K)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (total : (∑ i, (rows i).length) = M)
    (hp : 0 < p) (large : 64 * max n p < M) :
    let B := Nat.sqrt (262144*(n*p)^2/M^3) + 1
    M ≤ 2 * halfSixLevelLoss (Nat.log 2 (4*B)) * K := by
  intro B
  apply profile.spread rows ss free total hp
  intro S few
  let W := ∑ i ∈ S, (rows i).length
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (by omega)
  have size : S.card ≤ p := by simpa using card_le_univ S
  rcases half_four_row_subset_cubic rows ss four S with small | small | cube
  · omega
  · omega
  by_contra! bad
  have lt : 262144*(n*p)^2/M^3 < B^2 := Nat.lt_succ_sqrt' _
  have fit : B^2 ≤ 262144*(n*p)^2/M^3 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega) : 0 < M^3)).mpr
    calc
      _ ≤ B^2*(2*W)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad.le _)
      _ = (8*B^2)*W^3 := by ring
      _ ≤ (8*B^2)*(32768*(n*S.card)^2) := Nat.mul_le_mul_left _ cube
      _ = 262144*(n*(S.card*B))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ few.le) _)
  exact (Nat.not_lt_of_le fit) lt

/-- One literal witness at the exact half-six maximum. It has both
the simultaneous comparison and a bound from the cubic slack alone. -/
theorem halfSix_literal_maximum_profile (hn : 0 < n) (hp : 0 < p)
    (capacity : p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0)) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 6 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        HalfBridgeFree (Before clean) 6 ∧ listOutputAverageCaps clean ∧
        let H := ∑ i, (clean i).length
        let B := Nat.sqrt (262144*(n*p)^2/M^3) + 1
        H ≤ M ∧ HalfSixProfile n p M (18*H) ∧
        M ≤ 2 * halfSixLevelLoss (Nat.log 2 (4*B)) * (18*H) := by
  have feasible := (literal_half_feasible_iff_of_four_le (k := 6) (by decide)).mpr capacity
  obtain ⟨rows,distinct,valid,ok,maximal,dense,long⟩ :=
    localOrderDistinctExtremal_isDense (k := 6) true hp feasible
  have free : HalfBridgeFree (Before rows) 6 := ok
  have square := distinctPathCount_le_square rows distinct (fun i => (valid i).1)
    (fun i => (valid i).2) (by decide) free
  obtain ⟨v,hv,q,hq,out,inj,ne,ss,legal,caps,base,under,profile⟩ :=
    halfSix_distinct_profile hn hp dense long square
  refine ⟨rows,distinct,valid,free,maximal,v,hv,q,hq,out,inj,ne,ss,legal,caps,under,profile,?_⟩
  by_cases big : 64 * max n p < ∑ i, (rows i).length
  · exact profile.cubic rows (fun i => (valid i).2) free rfl hp big
  refine (le_of_not_gt big).trans (Nat.mul_le_mul ?_ base)
  exact (by decide : 64 ≤ 2*halfSixLevelLoss 0).trans
    (Nat.mul_le_mul_left _ (halfSixLevelLoss_mono (Nat.zero_le _)))

end OnlineReachabilityPreservers
