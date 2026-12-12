import OnlineReachabilityPreservers.SynchronizedFullCleaning

/-! Keep every piece of long rows. Only short rows need trimming. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

private theorem heavy_trim_score {M K H T p B L : ℕ}
    (hp : 0 < p) (enough : 3*M ≤ 5*K)
    (cost : B*L ≤ H) (part : H ≤ K) (width : 31*M ≤ 8*(L*p))
    (room : 3*B < p)
    (paid : (p-3*B)*(K-H) ≤ (p-B)*T) :
    27*M ≤ 50*(H+T) := by
  have mul : (p-3*B)*K+2*B*H ≤ (p-B)*(H+T) := by
    have e : p-B = (p-3*B)+2*B := by omega
    rw [← Nat.sub_add_cancel part] at paid ⊢
    simp only [Nat.add_sub_cancel] at paid
    rw [mul_add,add_assoc,← add_mul,← e,mul_add]
    exact le_trans (Nat.add_le_add_right paid _) (by rw [add_comm])
  have paid' : ((p:ℝ)-3*B)*K+2*B*H ≤ ((p:ℝ)-B)*(H+T) := by
    have h := (show ((↑(p-3*B):ℝ)*K+2*B*H) ≤ (↑(p-B):ℝ)*(H+T) by exact_mod_cast mul)
    simpa only [Nat.cast_sub (show B ≤ p by omega),Nat.cast_sub room.le,
      Nat.cast_mul,Nat.cast_ofNat] using h
  have hK : 3*(M:ℝ) ≤ 5*K := by exact_mod_cast enough
  have hH : (B:ℝ)*L ≤ H := by exact_mod_cast cost
  have hL : 31*(M:ℝ) ≤ 8*(L*(p:ℝ)) := by exact_mod_cast width
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  have light : 0 < (p:ℝ)-3*B := sub_pos.mpr (by exact_mod_cast room)
  have rem : 0 < (p:ℝ)-B := sub_pos.mpr (by exact_mod_cast (show B < p by omega))
  have low : 31*(M:ℝ)*B ≤ 8*p*H := by
    linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) B),
      mul_le_mul_of_nonneg_left hH pos.le]
  have s : 0 ≤ (M:ℝ)*(5*(p:ℝ)-55*(B:ℝ))^2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have t : 27*(M:ℝ) ≤ 50*((H:ℝ)+T) := by
    apply le_of_mul_le_mul_left _ (mul_pos pos rem)
    linarith only [mul_le_mul_of_nonneg_left paid' pos.le,
      mul_le_mul_of_nonneg_left hK (mul_pos pos light).le,
      mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) B),s,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (sq_nonneg (p:ℝ)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (sq_nonneg (B:ℝ))]
  exact_mod_cast t

/-- Keep the designated pieces, which account for the cost of all
boundaries. The other pieces alone can absorb the row-budget loss. -/
theorem trim_with_long_rows {J : Type*} [Fintype J] [DecidableEq J]
    {M K p B L : ℕ} (weight : J → ℕ) (heavy : Finset J)
    (hp : 0 < p) (hm : 0 < M) (enough : 3*M ≤ 5*K) (upper : K ≤ M)
    (total : (∑ j, weight j) = K) (width : 31*M ≤ 8*(L*p))
    (cost : B*L ≤ ∑ j ∈ heavy, weight j) (count : heavy.card ≤ 3*B)
    (all : Fintype.card J ≤ p+2*B) :
    ∃ keep : Finset J, keep.card ≤ p ∧ 27*M ≤ 50*(∑ j ∈ keep, weight j) := by
  let H := ∑ j ∈ heavy, weight j
  let light := univ \ heavy
  have part : H ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq total
  have room : 3*B < p := by
    refine Nat.lt_of_mul_lt_mul_right (show (3*B)*M < p*M from ?_)
    nlinarith only [Nat.mul_le_mul_left B width, Nat.mul_le_mul_right p (cost.trans (part.trans upper)),
      Nat.mul_pos hm hp]
  have number : light.card + heavy.card = Fintype.card J := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ heavy)
  have expansion : (p-3*B)*light.card ≤ (p-B)*(p-heavy.card) := calc
    _ ≤ (p-3*B)*(p-heavy.card + 2*B) := Nat.mul_le_mul_left _ (by omega)
    _ = (p-3*B)*(p-heavy.card) + (p-3*B)*(2*B) := by ring
    _ ≤ (p-3*B)*(p-heavy.card) + (p-heavy.card)*(2*B) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = (p-3*B+2*B)*(p-heavy.card) := by ring
    _ = _ := by rw [show p-3*B+2*B = p-B by omega]
  obtain ⟨t,sub,budget,paid⟩ := trim_weights_ratio light weight (by omega : p-3*B ≤ p-B) expansion
  have split : (∑ j ∈ light, weight j)+H = K :=
    (sum_sdiff (subset_univ heavy)).trans total
  have dis : Disjoint heavy t :=
    disjoint_left.mpr fun _ h ht => (mem_sdiff.mp (sub ht)).2 h
  refine ⟨heavy ∪ t,(card_union_le ..).trans (by omega),?_⟩
  rw [sum_union dis]
  apply heavy_trim_score hp enough cost part width room
  rw [show K-H = ∑ j ∈ light, weight j by omega]
  exact paid

end OnlineReachabilityPreservers
