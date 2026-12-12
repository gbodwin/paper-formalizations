import OnlineReachabilityPreservers.GeneralInitial
import OnlineReachabilityPreservers.HalfSixSingleLog

/-! A cubic tail estimate reduces the range of length scales needed for half-six cleaning. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

/-- Restricting to any set of rows preserves the arrival order. -/
theorem half_four_row_subset_cubic (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 4)
    (S : Finset (Fin p)) :
    let W := ∑ i ∈ S, (rows i).length
    W ≤ 32*n ∨ W ≤ 16*S.card ∨ W^3 ≤ 32768*(n*S.card)^2 := by
  let e := S.orderEmbOfFin rfl
  let part (i : Fin S.card) := rows (e i)
  have legal : HalfBridgeFree (Before part) 4 := by
    intro k hk b early
    exact free hk (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  have total : (∑ i ∈ S, (rows i).length) = ∑ i, (part i).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl, sum_map]
    rfl
  dsimp only
  rw [total]
  simpa only [Fintype.card_fin] using lemma27_list part (fun i => simple _) legal

/-- The mass W in rows of length at least d obeys W d² ≤ 32768 n²
unless it is at most linear in n or the threshold is at most 16. -/
theorem half_four_long_row_tail (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 4)
    (S : Finset (Fin p)) {d : ℕ} (large : 16 < d) (long : ∀ i ∈ S, d ≤ (rows i).length) :
    let W := ∑ i ∈ S, (rows i).length
    W ≤ 32*n ∨ W*d^2 ≤ 32768*n^2 := by
  intro W
  have lower : S.card*d ≤ W := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum long
  by_cases small : W ≤ 32*n
  · exact .inl small
  right
  have pos : 0 < S.card := by
    by_contra! h
    have eq := card_eq_zero.mp (by omega : S.card = 0)
    simp [W,eq] at small
  have cube : W^3 ≤ 32768*(n*S.card)^2 := by
    rcases half_four_row_subset_cubic rows simple free S with a|a|a
    · exact (small a).elim
    · have lt := Nat.mul_lt_mul_of_pos_left large pos
      rw [mul_comm S.card 16] at lt
      exact (lt.not_ge (lower.trans a)).elim
    exact a
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card^2 by positivity)
  calc
    W*d^2*S.card^2 = W*(S.card*d)^2 := by ring
    _ ≤ W*W^2 := Nat.mul_le_mul_left W (Nat.pow_le_pow_left lower _)
    _ = W^3 := by ring
    _ ≤ _ := cube.trans_eq (by ring)

/-- Above linear mass, at least half of the incidences are on rows
of length at most the indicated square-root threshold. -/
theorem half_four_keep_short_rows (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 4)
    (dense : 64*n < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ short : Fin p → List (Fin n), (∀ i, (short i).Sublist (rows i)) ∧
      M ≤ 2 * ∑ i, (short i).length ∧
      ∀ i, (short i).length ≤ max 16 (Nat.sqrt (65536*n^2/M)) := by
  intro M
  change 64*n < M at dense
  let D := max 16 (Nat.sqrt (65536*n^2/M))
  let S := univ.filter fun i => D < (rows i).length
  let W := ∑ i ∈ S, (rows i).length
  have small : 2*W ≤ M := by
    rcases half_four_long_row_tail rows simple free S (d := D+1)
        (Nat.lt_succ_of_le (le_max_left ..)) (fun i h => (mem_filter.mp h).2) with le | le
    · change W ≤ 32*n at le
      omega
    have lt : 65536*n^2/M < (D+1)^2 := by
      rw [sq (D+1),← Nat.sqrt_lt]
      exact Nat.lt_succ_of_le (le_max_right ..)
    have big := (Nat.div_lt_iff_lt_mul (show 0 < M by omega)).mp lt
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (D+1)^2 by positivity)
    rw [mul_assoc,mul_comm M]
    change W*(D+1)^2 ≤ 32768*n^2 at le
    omega
  let short (i) := if D < (rows i).length then [] else rows i
  have balance : W + (∑ i, (short i).length) = M := by
    unfold W S M
    rw [sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : D < (rows i).length <;> simp [short,h]
  refine ⟨short,fun i => ?_,by omega,fun i => ?_⟩
  · unfold short
    split
    · exact List.nil_sublist _
    exact List.Sublist.refl _
  · change (short i).length ≤ D
    unfold short
    split
    · exact Nat.zero_le _
    · omega

/-- The number of scales depends only on the slack in the cubic
inequality, measured before passing to the subset of short rows. -/
private theorem scale_log {n p M W : ℕ} (high : 64*p < M) (half : M ≤ 2*W) :
    Nat.log 2 (2*p*max 16 (Nat.sqrt (65536*n^2/M))/W) ≤
      Nat.log 4 (1048576*(n*p)^2/M^3) := by
  let D := Nat.sqrt (65536*n^2/M)
  have m : 0 < M := by omega
  have w : 0 < W := by omega
  by_cases low : D ≤ 16
  · rw [max_eq_left low,Nat.div_eq_of_lt (by omega : 2*p*16 < W),show Nat.log 2 0 = 0 by decide]
    exact Nat.zero_le _
  rw [max_eq_right (le_of_not_ge low)]
  let t := 2*p*D/W
  change Nat.log 2 t ≤ _
  by_cases empty : t = 0
  · rw [empty,show Nat.log 2 0 = 0 by decide]; exact Nat.zero_le _
  have bd : D^2*M ≤ 65536*n^2 := by
    rw [← Nat.le_div_iff_mul_le m,sq]
    exact Nat.sqrt_le _
  have tw : t*M ≤ 4*p*D := by
    calc
      _ ≤ t*(2*W) := Nat.mul_le_mul_left _ half
      _ = 2*(t*W) := by ring
      _ ≤ 2*(2*p*D) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have fit : t^2 ≤ 1048576*(n*p)^2/M^3 := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < M^3)]
    calc
      _ = (t*M)^2*M := by ring
      _ ≤ (4*p*D)^2*M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tw _)
      _ = 16*p^2*(D^2*M) := by ring
      _ ≤ 16*p^2*(65536*n^2) := Nat.mul_le_mul_left _ bd
      _ = _ := by ring
  apply Nat.le_log_of_pow_le (by decide : 1 < 4)
  rw [show 4 = 2^2 from rfl,← pow_mul,mul_comm 2, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 empty) 2).trans fit

/-- Choose the better of the inverse-density and cubic scale counts.
The latter stays bounded whenever M³ is at least a fixed positive
multiple of (np)². -/
def halfSixScaleLoss (n p M : ℕ) :=
  min (1536000*(Nat.log 2 (2*p*n/M)+1)) (3072000*(Nat.log 4 (1048576*(n*p)^2/M^3)+1))

/-- Unconditional output-average cleaning at half cutoff six. -/
theorem regularization_list_output_average_half_six_cubic_log
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ halfSixScaleLoss n p M * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  unfold halfSixScaleLoss
  rcases le_total (1536000*(Nat.log 2 (2*p*n/M)+1))
      (3072000*(Nat.log 4 (1048576*(n*p)^2/M^3)+1)) with le | le
  · rw [min_eq_left le]
    exact regularization_list_output_average_half_six_single_log rows simple free positive
  rw [min_eq_right le]
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card simple univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : M ≤ 64 * max n p
  · have bound : M ≤ 64 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,clean,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 6) true
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left _ _),q,hq.trans (min_le_left _ _),clean,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ (by omega)),cap,caps⟩
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (by omega)
  obtain ⟨short,sub,half,cap⟩ := half_four_keep_short_rows rows simple four (by change 64*n < M; omega)
  let W := ∑ i, (short i).length
  change M ≤ 2*W at half
  have scale := scale_log (n := n) (p := p) (by omega : 64*p < M) half
  obtain ⟨kept,inside,lower,mean⟩ := exists_capped_row_scale short cap (by change 0 < W; omega)
  have below (i) := (inside i).trans (sub i)
  have ok : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple below free
  let N := Nat.log 4 (1048576*(n*p)^2/M^3)+1
  have mass : M ≤ 4*N*(∑ i, (kept i).length) := by
    refine half.trans ((Nat.mul_le_mul_left 2 lower).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.succ_le_succ scale))
  have result := regularization_list_output_average_half_six_of_row_mean kept
    (fun j => (below j).nodup (simple j)) ok hn hp (by omega : n ≤ M) (by omega : p ≤ M)
    mass (sum_le_sum fun j _ => (below j).length_le) mean
  rw [← mul_assoc 768000 4] at result
  exact result

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_half_six_cubic_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 6 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ (halfSixScaleLoss n p M)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p 6 true hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_half_six_cubic_log
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_half_six_cubic_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (capacity : p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0)) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 6 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        HalfBridgeFree (Before clean) 6 ∧
        M ≤ (18*(halfSixScaleLoss n p M))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have feasible := (literal_half_feasible_iff_of_four_le (k := 6) (by decide)).mpr capacity
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 6) true hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by decide) hn hp dense
      (fun _ => regularization_list_output_average_half_six_cubic_log
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

/-- A bounded cubic ratio gives constant retention, with no local
conditions on either the return patterns or the distribution of lengths. -/
theorem regularization_list_output_average_half_six_of_cubic_ratio {C : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length)
    (ratio : (n*p)^2 ≤ C * (∑ i, (rows i).length)^3) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (3072000*(Nat.log 4 (1048576*C)+1))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  obtain ⟨v,hv,q,hq,clean,nd,ok,mass,upper,caps⟩ :=
    regularization_list_output_average_half_six_cubic_log rows simple free positive
  refine ⟨v,hv,q,hq,clean,nd,ok,mass.trans (Nat.mul_le_mul_right _ ?_),upper,caps⟩
  have bound : 1048576*(n*p)^2/M^3 ≤ 1048576*C := by
    have pos : 0 < M := positive
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M^3 by positivity)
    rw [mul_assoc 1048576 C]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ ratio)
  exact (min_le_right ..).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right bound)))

end OnlineReachabilityPreservers
