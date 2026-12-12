import OnlineReachabilityPreservers.HalfSixRateCleaning

/-! Count whole bands of row budgets admitting constant retention at the output averages. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p q : ℕ}

/-- A fixed subfamily size at least a quarter of the row count suffices.
Only the mass of subfamilies of that size enters the test. -/
theorem half_six_cleaning_of_quarter_gain
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (fit : q ≤ p) (quarter : p ≤ 4*q)
    (gain : ∀ S : Finset (Fin p), S.card = q →
      17 * (∑ i ∈ S, (rows i).length) ≤ 16 * ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ r ≤ p, ∃ clean : Fin r → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*272)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change n ≤ M at dense
  let D := 4*M/p
  let S := univ.filter fun i => D < (rows i).length
  let W := ∑ i ∈ S, (rows i).length
  have count : S.card ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ (hn.trans_le dense)
    apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 4 by decide)
    calc
      4 * (S.card*M) = ∑ _i ∈ S, 4*M := by rw [sum_const,smul_eq_mul,mul_left_comm]
      _ ≤ ∑ i ∈ S, p*(rows i).length := sum_le_sum fun i h =>
        ((Nat.div_lt_iff_lt_mul hp).mp (mem_filter.mp h).2).le.trans_eq (mul_comm _ _)
      _ ≤ p*M := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      _ ≤ 4*(q*M) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ quarter
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) count
    (by rw [card_univ,Fintype.card_fin]; omega)
  have little : 17*W ≤ 16*M :=
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)).trans (gain T size)
  let short (i) := if D < (rows i).length then [] else rows i
  let H := ∑ i, (short i).length
  have balance : W + H = M := by
    unfold W S H M
    rw [sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : D < (rows i).length <;> simp [short,h]
  have cap (i) : (short i).length ≤ D := by
    unfold short
    split
    · simp
    · omega
  have inside (i) : (short i).Sublist (rows i) := by
    unfold short
    split
    · exact List.nil_sublist _
    exact List.Sublist.refl _
  have scale : 2*p*D/H ≤ 136 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    refine (Nat.div_mul_le_self _ _).trans ?_
    calc
      _ = 2*(D*p) := by ring
      _ ≤ 2*(4*M) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ 136*H := by omega
  obtain ⟨kept,sub',lower,mean⟩ := exists_capped_row_scale short cap (by change 0 < H; omega)
  have below (i) := (sub' i).trans (inside i)
  have ok : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple below free
  have mass : M ≤ 272*(∑ i, (kept i).length) := by
    have bound : 2*(Nat.log 2 (2*p*D/H)+1) ≤ 16 :=
      (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.log_mono_right scale))).trans (by decide)
    have h : H ≤ 16*(∑ i, (kept i).length) := lower.trans (Nat.mul_le_mul_right _ bound)
    omega
  exact regularization_list_output_average_half_six_of_row_mean kept
    (fun i => (below i).nodup (simple i)) ok hn hp dense long mass
    (sum_le_sum fun i _ => (below i).length_le) mean

/-- The two conventions for counting paths.  Literal systems are sets
of distinct nonempty simple paths with their arrival order. -/
def HalfSixInput (literal : Bool) (rows : Fin p → List (Fin n)) : Prop :=
  (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
  (literal = true → Function.Injective rows ∧ ∀ i, rows i ≠ [])

/-- One exact maximizing family and a constant-retention witness under
both budgets, at the output averages and with the same path convention. -/
def HalfSixGoodBudget (literal : Bool) (n p : ℕ) : Prop :=
  ∃ rows : Fin p → List (Fin n), HalfSixInput literal rows ∧
    (∀ other : Fin p → List (Fin n), HalfSixInput literal other →
      (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
    ∃ v ≤ n, ∃ r ≤ p, ∃ clean : Fin r → List (Fin v), HalfSixInput literal clean ∧
      (∑ i, (rows i).length) ≤ (18*(768000*272))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (rows i).length) ∧ listOutputAverageCaps clean

private theorem dyadic_maximum {literal : Bool} (hn : 0 < n) (hp : 0 < p)
    (cap : literal = true → p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0)) :
    ∃ rows : Fin p → List (Fin n), HalfSixInput literal rows ∧
      (∀ other : Fin p → List (Fin n), HalfSixInput literal other →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      n ≤ ∑ i, (rows i).length ∧ p ≤ ∑ i, (rows i).length := by
  cases literal with
  | false =>
    obtain ⟨rows,simple,ok,maximal,dense,long⟩ := localOrderExtremal_isDense n p 6 true hn hp
    exact ⟨rows,⟨simple,ok,by simp⟩,fun other h => maximal other h.1 h.2.1,dense,long⟩
  | true =>
    have feasible := (literal_half_feasible_iff_of_four_le (k := 6) (by decide)).mpr (cap rfl)
    obtain ⟨rows,dist,valid,ok,maximal,dense,long⟩ :=
      localOrderDistinctExtremal_isDense (k := 6) true hp feasible
    exact ⟨rows,⟨fun i => (valid i).2,ok,fun _ => ⟨dist,fun i => (valid i).1⟩⟩,
      fun other h => maximal other (h.2.2 rfl).1 (fun i => ⟨(h.2.2 rfl).2 i,h.1 i⟩) h.2.1,dense,long⟩

private theorem dyadic_restrict {literal : Bool} {rows : Fin p → List (Fin n)}
    (ok : HalfSixInput literal rows) (S : Finset (Fin p)) (size : S.card = q) :
    ∃ part : Fin q → List (Fin n), HalfSixInput literal part ∧
      (∑ i ∈ S, (rows i).length) = ∑ i, (part i).length := by
  let e := S.orderEmbOfFin size
  refine ⟨rows ∘ e,⟨fun i => ok.1 _,?_,?_⟩,?_⟩
  · intro k hk b early
    exact ok.2.1 hk (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  · intro lit
    exact ⟨(ok.2.2 lit).1.comp e.injective,fun i => (ok.2.2 lit).2 _⟩
  · conv_lhs => rw [← S.map_orderEmbOfFin_univ size, sum_map]
    rfl

private theorem dyadic_good {literal : Bool} {rows : Fin p → List (Fin n)}
    (ok : HalfSixInput literal rows)
    (maximal : ∀ other : Fin p → List (Fin n), HalfSixInput literal other →
      (∑ i, (other i).length) ≤ ∑ i, (rows i).length)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (fit : q ≤ p) (quarter : p ≤ 4*q)
    (gain : ∀ S : Finset (Fin p), S.card = q →
      17 * (∑ i ∈ S, (rows i).length) ≤ 16 * ∑ i, (rows i).length) :
    HalfSixGoodBudget literal n p := by
  refine ⟨rows,ok,maximal,?_⟩
  have clean := half_six_cleaning_of_quarter_gain rows ok.1 ok.2.1 hn hp dense long fit quarter gain
  cases literal with
  | false =>
    obtain ⟨v,hv,r,hr,out,simple,free,lower,upper,caps⟩ := clean
    exact ⟨v,hv,r,hr,out,⟨simple,free,by simp⟩,lower.trans
      (Nat.mul_le_mul_right _ (by decide : 768000*272 ≤ 18*(768000*272))),upper,caps⟩
  | true =>
    obtain ⟨v,hv,r,hr,out,dist,ne,simple,free,lower,upper,caps⟩ :=
      regularization_list_output_average_distinct_of_indexed_with_retention
        (half := true) (k := 6) (retention := 768000*272) rows
        (ok.2.2 rfl).1 (ok.2.2 rfl).2 ok.1 ok.2.1 (by decide) hn hp dense (fun _ => clean)
    exact ⟨v,hv,r,hr,out,⟨simple,free,fun _ => ⟨dist,ne⟩⟩,lower,upper,caps⟩

/-- Restricting in the inherited order bounds any set of at most q
rows by the maximum at exactly q. Pad the index set inside the family. -/
private theorem dyadic_bound_subset {literal : Bool} {B : ℕ}
    (fit : q ≤ p) (bound : ∀ part : Fin q → List (Fin n), HalfSixInput literal part →
      (∑ i, (part i).length)^10 ≤ B)
    {rows : Fin p → List (Fin n)} (ok : HalfSixInput literal rows)
    (S : Finset (Fin p)) (small : S.card ≤ q) :
    (∑ i ∈ S, (rows i).length)^10 ≤ B := by
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) small
    (by rw [card_univ,Fintype.card_fin]; exact fit)
  obtain ⟨part,h,eq⟩ := dyadic_restrict ok T size
  exact (Nat.pow_le_pow_left ((sum_le_sum_of_subset sub).trans_eq eq) 10).trans (bound part h)

/-- At most doubling the row budget costs at most a factor two. -/
theorem half_six_budget_double {literal : Bool} {B : ℕ} (fit : q ≤ p) (double : p ≤ 2*q)
    (bound : ∀ part : Fin q → List (Fin n), HalfSixInput literal part →
      (∑ i, (part i).length)^10 ≤ B)
    (rows : Fin p → List (Fin n)) (ok : HalfSixInput literal rows) :
    (∑ i, (rows i).length)^10 ≤ 2^10*B := by
  obtain ⟨S,_,_,size⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin p)))
    (Nat.zero_le q) (by rw [card_univ,Fintype.card_fin]; exact fit)
  have size' : Sᶜ.card ≤ q := by rw [card_compl,Fintype.card_fin,size]; omega
  let a := ∑ i ∈ S, (rows i).length
  let b := ∑ i ∈ Sᶜ, (rows i).length
  have balance : a+b=∑ i, (rows i).length := sum_add_sum_compl S _
  have big : (max a b)^10 ≤ B := by
    rcases le_total a b with h|h
    · rw [max_eq_right h]; exact dyadic_bound_subset fit bound ok _ size'
    · rw [max_eq_left h]; exact dyadic_bound_subset fit bound ok _ size.le
  calc
    _ ≤ (2*max a b)^10 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^10*B := by rw [mul_pow]; exact Nat.mul_le_mul_left _ big

/-- Failure of constant retention forces slow growth even relative
to a budget as small as one quarter of the current one. -/
theorem half_six_budget_slow {literal : Bool} {B : ℕ}
    (hn : 0 < n) (hp : 0 < p) (fit : q ≤ p) (quarter : p ≤ 4*q)
    (cap : literal = true → p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0))
    (bound : ∀ part : Fin q → List (Fin n), HalfSixInput literal part →
      (∑ i, (part i).length)^10 ≤ B)
    (bad : ¬ HalfSixGoodBudget literal n p)
    (other : Fin p → List (Fin n)) (valid : HalfSixInput literal other) :
    (∑ i, (other i).length)^10 ≤ 2*B := by
  obtain ⟨rows,ok,maximal,dense,long⟩ := dyadic_maximum hn hp cap
  have neg := mt (dyadic_good ok maximal hn hp dense long fit quarter) bad
  push Not at neg
  obtain ⟨S,size,large⟩ := neg
  refine (Nat.pow_le_pow_left (maximal other valid) _).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (16:ℕ)^10)
  calc
    _ = (16*(∑ i, (rows i).length))^10 := (mul_pow _ _ _).symm
    _ ≤ (17*(∑ i ∈ S, (rows i).length))^10 := Nat.pow_le_pow_left large.le _
    _ ≤ (16^10*2)*B := by
      rw [mul_pow]
      exact Nat.mul_le_mul (by decide) (dyadic_bound_subset fit bound ok S size.le)
    _ = _ := mul_assoc _ _ _

/-- Every integer budget in the half-open interval must work. -/
def HalfSixGoodBand (literal : Bool) (n a : ℕ) : Prop :=
  ∀ p, a ≤ p → p < 2*a → HalfSixGoodBudget literal n p

open scoped Classical in
noncomputable def halfSixGoodBands (literal : Bool) (n b m : ℕ) : Finset ℕ :=
  (range m).filter fun i => HalfSixGoodBand literal n (b*2^(i+1))

/-- In a good band take the left endpoint. In a bad band take a
counterexample. Only the first choice can more than double the tenth
power of the mass. No monotonicity of the literal maximum is assumed. -/
theorem half_six_band_growth {literal : Bool} {b m B : ℕ}
    (hn : 0 < n) (hb : 0 < b)
    (cap : literal = true → 2*(b*2^m) ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0))
    (base : ∀ part : Fin b → List (Fin n), HalfSixInput literal part →
      (∑ i, (part i).length)^10 ≤ B) :
    ∃ p, b*2^m ≤ p ∧ p < 2*(b*2^m) ∧
      ∀ rows : Fin p → List (Fin n), HalfSixInput literal rows →
        (∑ i, (rows i).length)^10 ≤ 2^(m+9*(halfSixGoodBands literal n b m).card)*B := by
  classical
  induction m with
  | zero =>
    refine ⟨b,by simp,by simp; omega,?_⟩
    simpa [halfSixGoodBands] using base
  | succ m ih =>
    have double : b*2^(m+1) = 2*(b*2^m) := by rw [pow_succ]; ring
    obtain ⟨q,lo,hi,prev⟩ := ih (fun h => le_trans (by omega) (cap h))
    have fresh : m ∉ halfSixGoodBands literal n b m := by simp [halfSixGoodBands]
    have pos : 0 < b*2^(m+1) := by positivity
    by_cases good : HalfSixGoodBand literal n (b*2^(m+1))
    · refine ⟨b*2^(m+1),le_rfl,by omega,?_⟩
      have eq : halfSixGoodBands literal n b (m+1) = insert m (halfSixGoodBands literal n b m) := by
        simp [halfSixGoodBands,range_add_one,filter_insert,good]
      rw [eq,card_insert_of_notMem fresh,
        show m+1+9*((halfSixGoodBands literal n b m).card+1) =
          10+(m+9*(halfSixGoodBands literal n b m).card) by omega,pow_add 2 10,mul_assoc]
      exact half_six_budget_double (by omega) (by omega) prev
    · have eq : halfSixGoodBands literal n b (m+1) = halfSixGoodBands literal n b m := by
        simp [halfSixGoodBands,range_add_one,filter_insert,good]
      unfold HalfSixGoodBand at good
      push Not at good
      obtain ⟨p,lower,upper,bad⟩ := good
      refine ⟨p,lower,upper,?_⟩
      rw [eq,show m+1+9*(halfSixGoodBands literal n b m).card =
        1+(m+9*(halfSixGoodBands literal n b m).card) by omega,pow_add 2 1,pow_one,mul_assoc]
      exact half_six_budget_slow hn (pos.trans_le lower) (by omega) (by omega)
        (fun h => upper.le.trans (cap h)) prev bad

/-- Start at or below the square root of the vertex budget. The
unconditional cubic bound controls the initial mass by 32 n. -/
theorem half_six_good_band_count (literal : Bool) {b m : ℕ}
    (hb : 0 < b) (small : b^2 ≤ n)
    (cap : literal = true → 2*(b*2^m) ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0)) :
    (b*2^m)^10 ≤ 2^(m+9*(halfSixGoodBands literal n b m).card)*(32*n)^10 := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) small
  have base (part : Fin b → List (Fin n)) (ok : HalfSixInput literal part) :
      (∑ i, (part i).length)^10 ≤ (32*n)^10 := by
    apply Nat.pow_le_pow_left
    have four : HalfBridgeFree (Before part) 4 := fun _ h => ok.2.1 (by omega)
    have bound := lemma27_list part ok.1 four
    simp only [Fintype.card_fin] at bound
    rcases bound with a|a|a
    · exact a
    · have : b ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans small
      omega
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ ≤ 32768 * (n*b)^2 := a
      _ = 32768*n^2*b^2 := by ring
      _ ≤ 32768*n^2*n := Nat.mul_le_mul_left _ small
      _ = (32*n)^3 := by ring
  obtain ⟨p,lower,upper,bound⟩ := half_six_band_growth hn hb cap base
  have hp : 0 < p := lt_of_lt_of_le (by positivity) lower
  obtain ⟨rows,ok,_,_,long⟩ := dyadic_maximum hn hp (fun h => upper.le.trans (cap h))
    (literal := literal)
  exact (Nat.pow_le_pow_left (lower.trans long) _).trans (bound rows ok)

/-- For 4^t ≤ n ≤ 4^(t+1), count good bands among the 3t-2 dyadic bands
from 2^(t+1) up to but excluding 2^(4t-1). Both path conventions are feasible throughout. -/
theorem half_six_many_good_bands (literal : Bool) {t : ℕ} (ht : 0 < t)
    (lo : 4^t ≤ n) (hi : n ≤ 4^(t+1)) :
    17*t ≤ 88 + 9*(halfSixGoodBands literal n (2^t) (3*t-2)).card := by
  have sq : (2^t)^2 ≤ n := by rw [← pow_mul,mul_comm,pow_mul]; exact lo
  have twice : 2*(2*(2^t*2^(3*t-2))) ≤ n^2 := by
    refine le_trans ?_ (Nat.pow_le_pow_left sq 2)
    rw [← pow_add,← pow_succ',← pow_succ',← pow_mul,← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have cap : 2*(2^t*2^(3*t-2)) ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0) := by
    rw [Nat.choose_two_right]
    have hn : 1 ≤ n := (by positivity : 0 < 4^t).trans_le lo
    have eq : n*(n-1) = n^2-n := by rw [Nat.mul_sub,mul_one,pow_two]
    omega
  have count := half_six_good_band_count literal (by positivity) sq (m := 3*t-2) (fun _ => cap)
  have upper : 32*n ≤ 2^(5+2*(t+1)) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left 32 hi
  have total := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 10))
  rw [← pow_add,← pow_mul,← pow_mul,← pow_add] at total
  have exps := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp total
  omega

end OnlineReachabilityPreservers
