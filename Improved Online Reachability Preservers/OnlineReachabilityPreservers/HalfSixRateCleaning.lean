import OnlineReachabilityPreservers.HalfSixCubicLog
import OnlineReachabilityPreservers.LocalOnlineLimit

/-! Apply the limiting Theorem 38 rate to the upper tail of the row lengths. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

/-- If fewer than p/B rows never carry more than half the mass, it
suffices to consider a logarithmic number of length scales in B. -/
theorem regularization_list_output_average_half_six_of_row_concentration
    {B : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (spread : ∀ S : Finset (Fin p), S.card*B < p →
      2 * (∑ i ∈ S, (rows i).length) ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (3072000*(Nat.log 2 (4*B)+1))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change n ≤ M at dense
  change p ≤ M at long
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
        _ ≤ p*M := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    · simp [W,not_nonempty_iff_eq_empty.mp active]
  let short (i) := if D < (rows i).length then [] else rows i
  let H := ∑ i, (short i).length
  have balance : W + H = M := by
    unfold W S H M
    rw [sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : D < (rows i).length <;> simp [short,h]
  have half : M ≤ 2*H := by omega
  have cap (i) : (short i).length ≤ D := by
    unfold short
    split
    · exact Nat.zero_le _
    · omega
  have sub (i) : (short i).Sublist (rows i) := by
    unfold short
    split
    · exact List.nil_sublist _
    exact List.Sublist.refl _
  have scale : 2*p*D/H ≤ 4*B := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    refine (Nat.div_mul_le_self _ _).trans ?_
    calc
      _ = 2*(D*p) := by ring
      _ ≤ 2*(B*M) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ 2*(B*(2*H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half)
      _ = _ := by ring
  obtain ⟨kept,inside,lower,mean⟩ := exists_capped_row_scale short cap (by change 0 < H; omega)
  have below (i) := (inside i).trans (sub i)
  have ok : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple below free
  have mass : M ≤ 4*(Nat.log 2 (4*B)+1)*(∑ i, (kept i).length) := by
    refine half.trans ((Nat.mul_le_mul_left 2 lower).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (Nat.log_mono_right scale)))
  have result := regularization_list_output_average_half_six_of_row_mean kept
    (fun j => (below j).nodup (simple j)) ok hn hp dense long
    mass (sum_le_sum fun j _ => (below j).length_le) mean
  rw [← mul_assoc 768000 4] at result
  exact result

/-- The two nonlinear terms of Theorem 38, plus both linear terms. -/
noncomputable def halfSixRate (α ε : ℝ) (n p : ℕ) : ℝ :=
  (n:ℝ) + (n:ℝ)^((2+α)/(3+α)+ε)*(p:ℝ)^(2/(3+α)) +
    (n:ℝ)^(2-2*α+ε)*(p:ℝ)^α + p

private theorem scale_power {x p q b : ℝ} (one : 1 ≤ x) (nonneg : 0 ≤ q)
    (le : q*x^2 ≤ p) (exp : 1/2 ≤ b) : x*q^b ≤ p^b := by
  have pos : 0 ≤ x := by linarith
  have a : x ≤ (x^2)^b := by
    rw [← Real.rpow_natCast_mul pos]
    exact (Real.rpow_one x).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le one (by norm_num; linarith))
  calc
    _ ≤ (x^2)^b*q^b := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg nonneg _)
    _ = (q*x^2)^b := by rw [Real.mul_rpow nonneg (sq_nonneg x),mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg nonneg (sq_nonneg _)) le (by linarith)

/-- Reducing the row count by x² reduces the non-vertex terms by
at least a factor x. The slack depends only on the vertex budget. -/
theorem halfSixRate_shrink {α ε : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000))
    {q : ℕ} {x : ℝ} (one : 1 ≤ x) (le : (q:ℝ)*x^2 ≤ p) :
    x * (halfSixRate α ε n q - n) ≤ halfSixRate α ε n p := by
  have first : 1/2 ≤ 2/(3+α) :=
    (le_div_iff₀ (by linarith [ha.1] : 0 < 3+α)).mpr (by linarith [ha.2])
  have a := mul_le_mul_of_nonneg_left (scale_power one (Nat.cast_nonneg q) le first)
    (Real.rpow_nonneg (Nat.cast_nonneg n) ((2+α)/(3+α)+ε))
  have b := mul_le_mul_of_nonneg_left
    (scale_power one (Nat.cast_nonneg q) le (by linarith [ha.1] : 1/2 ≤ α))
    (Real.rpow_nonneg (Nat.cast_nonneg n) (2-2*α+ε))
  have c : (q:ℝ)*x ≤ p := (mul_le_mul_of_nonneg_left (by nlinarith : x ≤ x^2)
    (Nat.cast_nonneg q)).trans le
  unfold halfSixRate
  linarith only [a,b,c,(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

open Filter Topology in
/-- A uniform rate-sensitive bound. For each system C can be the
ceiling of the Theorem 38 rate divided by its mass. -/
theorem half_six_cleaning_at_theorem38_rate {α : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000))
    (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ {n p C : ℕ} (rows : Fin p → List (Fin n)),
        (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) 6 →
        0 < n → 0 < p → n ≤ ∑ i, (rows i).length → p ≤ ∑ i, (rows i).length →
        0 < C → halfSixRate α (ε n) n p ≤ (C:ℝ) * (∑ i, (rows i).length : ℕ) →
        let M := ∑ i, (rows i).length
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ max (4*K) (3072000*(Nat.log 2 (4*(4*K*C)^2)+1))*(∑ i, (clean i).length) ∧
          (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨ε,pos,lim,k,hk,bound⟩ := theorem38_list_limit.{0} ha hz
  let K := ⌈k⌉₊
  have cover : k ≤ (K:ℝ) := Nat.le_ceil _
  have pk : 0 < K := Nat.ceil_pos.mpr (by linarith)
  refine ⟨ε,pos,lim,K,pk,?_⟩
  intro n p C rows simple free hn hp dense long hc ratio M
  change halfSixRate α (ε n) n p ≤ (C:ℝ)*M at ratio
  by_cases low : M ≤ 4*K*n
  · exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp
      dense long (low.trans (Nat.mul_le_mul (le_max_left ..) (le_max_left ..)))
  let x := 4*K*C
  have one : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by unfold x; exact Nat.succ_le_of_lt (by positivity))
  have spread (S : Finset (Fin p)) (small : S.card*x^2 < p) :
      2 * (∑ i ∈ S, (rows i).length) ≤ M := by
    let e := S.orderEmbOfFin rfl
    let part (i : Fin S.card) := rows (e i)
    have legal : HalfBridgeFree (Before part) 4 := by
      intro j hj b early
      exact free (by omega) (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
    have total : (∑ i ∈ S, (rows i).length) = ∑ i, (part i).length := by
      conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl, sum_map]
      rfl
    let W := ∑ i, (part i).length
    have est : (W:ℝ) ≤ k * halfSixRate α (ε n) n S.card := by
      simpa only [W,Nat.cast_sum,Fintype.card_fin,halfSixRate] using
        bound (Fin n) S.card part (fun i => simple _) legal
    have nonneg : 0 ≤ halfSixRate α (ε n) n S.card := by unfold halfSixRate; positivity
    have major := est.trans (mul_le_mul_of_nonneg_right cover nonneg)
    have shrink := (halfSixRate_shrink (n := n) (ε := ε n) (q := S.card) (p := p) ha one
      (by exact_mod_cast small.le)).trans ratio
    have cap : 4*(K:ℝ)*(halfSixRate α (ε n) n S.card - n) ≤ M := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < C)
      unfold x at shrink
      push_cast at shrink
      linarith only [shrink]
    have high : 4*(K:ℝ)*n < M := by exact_mod_cast lt_of_not_ge low
    rw [total]
    change 2*W ≤ M
    exact_mod_cast (show 2*(W:ℝ) ≤ M by linarith only [major,cap,high])
  obtain ⟨v,hv,q,hq,clean,nd,ok,mass,upper,caps⟩ :=
    regularization_list_output_average_half_six_of_row_concentration rows simple free hn hp dense long spread
  exact ⟨v,hv,q,hq,clean,nd,ok,mass.trans (Nat.mul_le_mul_right _ (le_max_right ..)),upper,caps⟩

/-- Use whichever of the three length estimates is strongest. -/
noncomputable def halfSixRateLoss (α ε : ℝ) (K n p M : ℕ) :=
  let C := max 1 ⌈halfSixRate α ε n p / M⌉₊
  min (halfSixScaleLoss n p M) (max (4*K) (3072000*(Nat.log 2 (4*(4*K*C)^2)+1)))

open Filter Topology in
/-- No lower bound on the mass beyond positivity is needed for the
rate-sensitive loss. The same slack and constant work at all budgets. -/
theorem half_six_cleaning_best_rate {α : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000))
    (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ {n p : ℕ} (rows : Fin p → List (Fin n)),
        (∀ i, (rows i).Nodup) → HalfBridgeFree (Before rows) 6 →
        0 < ∑ i, (rows i).length →
        let M := ∑ i, (rows i).length
        ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
          (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
          M ≤ halfSixRateLoss α (ε n) K n p M*(∑ i, (clean i).length) ∧
          (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨ε,pos,lim,K,pk,rate⟩ := half_six_cleaning_at_theorem38_rate ha hz
  refine ⟨ε,pos,lim,K,pk,?_⟩
  intro n p rows simple free positive M
  change 0 < M at positive
  let C := max 1 ⌈halfSixRate α (ε n) n p / M⌉₊
  let F := max (4*K) (3072000*(Nat.log 2 (4*(4*K*C)^2)+1))
  change ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
    (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
    M ≤ min (halfSixScaleLoss n p M) F * (∑ i, (clean i).length) ∧
    (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean
  rcases le_total (halfSixScaleLoss n p M) F with le|le
  · rw [min_eq_left le]
    exact regularization_list_output_average_half_six_cubic_log rows simple free positive
  rw [min_eq_right le]
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card simple univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases large : max n p ≤ M
  · have cover : halfSixRate α (ε n) n p ≤ (C:ℝ) * M := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr positive : (0:ℝ) < M)).mp
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
    exact rate rows simple free hn hp (by change n ≤ M; omega) (by change p ≤ M; omega)
      (show 0 < C from Nat.zero_lt_one.trans_le (le_max_left ..)) cover
  have bound : M ≤ F * max (min n M) (min p M) := by
    have h : M ≤ max (min n M) (min p M) := by omega
    exact h.trans (Nat.le_mul_of_pos_left _ (by unfold F; omega))
  obtain ⟨v,hv,q,hq,clean,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_of_linear_mass_with_factor (k := 6) true
      (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
  exact ⟨v,hv.trans (min_le_left _ _),q,hq.trans (min_le_left _ _),clean,nd,ok,mass,cap,caps⟩

open Filter Topology in
/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_half_six_best_rate {α : ℝ}
    (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000)) (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ {n p : ℕ}, 0 < n → 0 < p →
        ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
          (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 6 →
            (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
          let M := ∑ i, (rows i).length
          ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
            (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
            M ≤ (halfSixRateLoss α (ε n) K n p M)*(∑ i, (clean i).length) ∧
            (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨ε,pos,lim,K,pk,rate⟩ := half_six_cleaning_best_rate ha hz
  refine ⟨ε,pos,lim,K,pk,?_⟩
  intro n p hn hp
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p 6 true hn hp
  exact ⟨rows,simple,ok,maximal,rate
    rows simple ok (hn.trans_le dense)⟩

open Filter Topology in
/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_half_six_best_rate {α : ℝ}
    (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000)) (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ {n p : ℕ}, 0 < n → 0 < p →
        p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0) →
        ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
          (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
          (∀ other : Fin p → List (Fin n), Function.Injective other →
            (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 6 →
            (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
          let M := ∑ i, (rows i).length
          ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
            Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
            HalfBridgeFree (Before clean) 6 ∧
            M ≤ (18*(halfSixRateLoss α (ε n) K n p M))*(∑ i, (clean i).length) ∧
            (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨ε,pos,lim,K,pk,rate⟩ := half_six_cleaning_best_rate ha hz
  refine ⟨ε,pos,lim,K,pk,?_⟩
  intro n p hn hp capacity
  have feasible := (literal_half_feasible_iff_of_four_le (k := 6) (by decide)).mpr capacity
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 6) true hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by decide) hn hp dense
      (fun _ => rate
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
