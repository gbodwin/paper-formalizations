import OnlineReachabilityPreservers.ActiveRemainderTrim
import OnlineReachabilityPreservers.HalfFiveLaterReverseContacts
import OnlineReachabilityPreservers.HalfFiveSparseSupportCleaning

/-! A short mean degree lets the latest incidences pay for a repair. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem occupied_labels_le_first_or_latest_cells {n p : ℕ}
    (rows : Fin p → List (Fin n)) : (occupiedRowLabels rows).card ≤ (firstOrLatestCells rows).card := by
  classical
  let active := occupiedRowLabels rows
  let places (v : active) := occurrences (fun i => (rows i).toFinset) v.val
  have present (v : active) : (places v).Nonempty := mem_occupiedRowLabels.mp v.property
  let latest (v : active) := (places v).max' (present v)
  have inLatest (v : active) : v.val ∈ rows (latest v) := by
    have atLatest : latest v ∈ occurrences (fun i => (rows i).toFinset) v.val :=
      max'_mem (places v) (present v)
    exact List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (rows i).toFinset)).mp atLatest)
  let tag (v : active) : firstOrLatestCells rows :=
    ⟨(latest v, v.val), mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, inLatest v⟩, Or.inr (by
      intro j later found
      exact (not_le_of_gt later) (le_max' (places v) j (mem_occurrences.mpr (List.mem_toFinset.mpr found))))⟩⟩
  have inject : Function.Injective tag := fun x y eq => Subtype.ext (congrArg (fun z => z.val.2) eq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tag inject

private theorem half_five_fit_active_vertex_copies {V I : Type*}
    [Fintype V] [LinearOrder V] [Fintype I] [LinearOrder I] {n p M T : ℕ}
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (width : ∀ i, (rows i).length ≤ 4 * M / p) (room : Fintype.card I ≤ p)
    (vertices : Fintype.card V ≤ T) (tFit : T ≤ n) (upper : (∑ i, (rows i).length) ≤ M)
    (enough : ∀ R loss : ℕ, R + loss = ∑ i, (rows i).length →
      4 * (4 * M / n - 1) * T * loss ≤ ((∑ i, (rows i).length) - (n - T) * (4 * M / n - 1))^2 →
      M + 2000 * frozenLowerPeelCharge n p M ≤ 2000 * R) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let D := 4 * M / n
  let _ : DecidableEq (OppositeCohortCopy rows D) :=
    (inferInstance : LinearOrder (OppositeCohortCopy rows D)).toDecidableEq
  have Dwide : 2 ≤ D := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have capacity := packed_degree_trim_capacity hn dense
  change 16 * M ≤ 4 * ((D - 1) * n) + 8 * n at capacity
  let copies := oppositeCohortCopiedRows rows D
  let raw := fun i => (copies i).toFinset
  let weight := fun v => (occurrences raw v).card
  have copySimple (i : I) : (copies i).Nodup :=
    List.Nodup.of_map Sigma.fst ((oppositeCohortCopiedRows_project rows D i).symm ▸ simple i)
  have copyLength (i : I) : (copies i).length = (rows i).length := by
    simpa only [List.length_map] using congrArg List.length (oppositeCohortCopiedRows_project rows D i)
  have rawMass : (∑ v, weight v) = ∑ i, (rows i).length := by
    change (∑ v, (occurrences raw v).card) = _
    rw [sum_occurrences]
    exact sum_congr rfl fun i _ => (List.toFinset_card_of_nodup (copySimple i)).trans (copyLength i)
  have copyFree := oppositeCohortCopiedRows_halfFive D simple free
  obtain ⟨degree, full, filled, rest⟩ := oppositeCohortCopiedRows_profile D Dwide unique
  obtain ⟨A, aFit, lostBound, _⟩ := trim_full_weight_blocks_quadratic_of_active_remainders
    weight full (show 0 < D - 1 by omega) tFit filled (rest.trans vertices) (by rw [rawMass]; omega)
  have inRows : (∑ i ∈ (univ : Finset I), (raw i ∩ A).card) = ∑ v ∈ A, weight v := by
    rw [← sum_occurrences (fun i => raw i ∩ A)]
    have exactOcc (v : OppositeCohortCopy rows D) :
        (occurrences (fun i => raw i ∩ A) v).card = if v ∈ A then weight v else 0 := by
      by_cases on : v ∈ A
      · have same : occurrences (fun i => raw i ∩ A) v = occurrences raw v := by
          ext i
          simp only [mem_occurrences, mem_inter, on, and_true]
        rw [ite_eq_left on, same]
      · have none : occurrences (fun i => raw i ∩ A) v = ∅ := by
          ext i
          simp only [mem_occurrences, mem_inter, on, and_false, notMem_empty]
        rw [ite_eq_right on, none, card_empty]
    simp_rw [exactOcc]
    rw [← sum_filter]
    simp
  have retained : (∑ i ∈ (univ : Finset I), (raw i ∩ A).card) +
      (∑ v ∈ univ \ A, weight v) = ∑ i, (rows i).length := by
    rw [inRows, add_comm, sum_sdiff (subset_univ A), rawMass]
  rw [rawMass] at lostBound
  have final := enough _ _ retained lostBound
  have fee : ((M - 1) / (4 * n)) * A.card + ((M - 1) / (4 * p)) * Fintype.card I ≤
      frozenLowerPeelCharge n p M := by
    unfold frozenLowerPeelCharge
    rw [Nat.mul_comm n, Nat.mul_comm p]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ aFit) (Nat.mul_le_mul_left _ room)
  refine regularization_list_frozen_of_rounded_peel_rectangle (half := true) (k := 5)
    copies copySimple copyFree hn hp (by omega) long (fun i => (copyLength i).trans_le (width i))
    degree (upper.trans' (sum_congr rfl fun i _ => copyLength i).le)
    A univ aFit (by simpa only [card_univ] using room) ?_
  simp only [card_univ]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2000 fee) M).trans final

private theorem row_retention_chord {f u r a u0 u1 r0 r1 : ℝ}
    (f0 : 0 ≤ f) (f1 : f ≤ 1) (upper : u ≤ 1) (split : r + a = u)
    (lower : (1 - f) * u0 + f * u1 ≤ u)
    (left : r0 ≤ u0 - u0^2 / 8) (right : r1 ≤ u1 - u1^2 / 8)
    (path : 8 * a ≤ u^2) :
    (1 - f) * r0 + f * r1 ≤ r := by
  let k := (1 - f) * u0 + f * u1
  have diff := mul_nonneg (sub_nonneg.mpr lower) (show 0 ≤ 8 - u - k by linarith)
  have chord : k^2 ≤ (1 - f) * u0^2 + f * u1^2 := by
    have nonnegative := mul_nonneg (mul_nonneg f0 (sub_nonneg.mpr f1)) (sq_nonneg (u0-u1))
    dsimp only [k]
    nlinarith only [nonnegative]
  have leftWeighted := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr f1)
  have rightWeighted := mul_le_mul_of_nonneg_left right f0
  have base : (1 - f) * r0 + f * r1 ≤ k - k ^ 2 / 8 := by
    dsimp only [k] at leftWeighted rightWeighted ⊢
    nlinarith only [leftWeighted, rightWeighted, chord]
  nlinarith only [diff, base, path, split]

private theorem degree_mean_endpoint_blend {h r0 r1 r R a goal : ℝ}
    (h0 : 4/5 ≤ h) (h1 : h ≤ 1) (upper : r ≤ 1) (split : R + a = r)
    (lower : (1 - (5*h-4))*r0 + (5*h-4)*r1 ≤ r)
    (small : r0 ≤ 3/4) (nonneg : 0 ≤ r1)
    (first : goal ≤ r0) (last : goal ≤ r1 - r1 ^ 2 / 15)
    (degree : 15*h*a ≤ (max 0 (r - (15/4)*(1-h)))^2) : goal ≤ R := by
  let f := 5*h-4
  let k := (1-f)*r0+f*r1
  let A := max 0 (r - (15/4)*(1-h))
  let B := max 0 (k - (15/4)*(1-h))
  have f0 : 0 ≤ f := by dsimp [f]; linarith
  have f1 : f ≤ 1 := by dsimp [f]; linarith
  have fFit : f ≤ h := by dsimp [f]; linarith
  have hPositive : 0 < h := by linarith
  have A0 : 0 ≤ A := le_max_left _ _
  have B0 : 0 ≤ B := le_max_left _ _
  have AB : B ≤ A := max_le_max_left _ (by linarith)
  have A1 : A ≤ 1 := max_le (by norm_num) (by linarith)
  have diff : A-B ≤ r-k := by
    by_cases nonnegative : 0 ≤ r - (15/4)*(1-h)
    · dsimp only [A]; rw [max_eq_right nonnegative]
      have bottom : k - (15/4)*(1-h) ≤ B := le_max_right _ _
      linarith
    · dsimp only [A]; rw [max_eq_left (le_of_not_ge nonnegative)]
      linarith
  have diffCharge : A^2-B^2 ≤ 15*h*(r-k) := by
    have first := mul_le_mul_of_nonneg_right diff (add_nonneg A0 B0)
    have second := mul_le_mul_of_nonneg_left
      (show A+B ≤ 15*h by linarith) (sub_nonneg.mpr lower)
    nlinarith only [first, second]
  have BBound : B ≤ f*r1 := by
    apply max_le (mul_nonneg f0 nonneg)
    have hs := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr f1)
    have relation : (1-f) * (3/4) = (15/4)*(1-h) := by dsimp [f]; ring
    dsimp only [k]
    linarith only [hs, relation]
  have square := mul_self_le_mul_self B0 BBound
  have cap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fFit f0) (sq_nonneg r1)
  have lossBound : B^2 ≤ h*f*r1^2 := by nlinarith only [square, cap]
  have firstWeighted := mul_le_mul_of_nonneg_left first (sub_nonneg.mpr f1)
  have lastWeighted := mul_le_mul_of_nonneg_left last f0
  have finalMargin : goal ≤ k-f*r1^2/15 := by dsimp only [k]; linarith only [firstWeighted, lastWeighted]
  have finalWeighted := mul_le_mul_of_nonneg_left finalMargin (show 0 ≤ 15*h by positivity)
  have sumPaid : 15*h*r = 15*h*R + 15*h*a := by rw [← split]; ring
  change 15*h*a ≤ A^2 at degree
  have obtained : 15*h*a ≤ h*f*r1^2 + 15*h*(r-k) := by
    linarith only [degree, diffCharge, lossBound]
  have result : 15*h*goal ≤ 15*h*R := calc
    _ ≤ 15*h*(k-f*r1^2/15) := finalWeighted
    _ = 15*h*r - (h*f*r1^2 + 15*h*(r-k)) := by ring
    _ ≤ 15*h*r - 15*h*a := sub_le_sub_left obtained _
    _ = 15*h*R := by rw [sumPaid]; ring
  exact le_of_mul_le_mul_left result (by positivity)

private theorem half_five_degree_mean_retention {h z u r R a b : ℝ}
    (h0 : 4/5 ≤ h) (h1 : h ≤ 1) (uUpper : u ≤ 1) (rUpper : r ≤ 1)
    (rowSplit : r + a = u) (degreeSplit : R + b = r)
    (repair : 1 + z*h ≤ 2*u) (path : 8*a ≤ u^2)
    (degree : 15*h*b ≤ (max 0 (r - (15/4)*(1-h)))^2) :
    (1/12 ≤ z → 487/1000 ≤ R) ∧ (2/17 ≤ z → 2002/4000 ≤ R) ∧ (2/27 ≤ z → 29/60 ≤ R) := by
  let f := 5*h-4
  have f0 : 0 ≤ f := by dsimp [f]; linarith
  have f1 : f ≤ 1 := by dsimp [f]; linarith
  have hn : 0 ≤ h := by linarith
  constructor
  · intro mean
    have credit := mul_le_mul_of_nonneg_right mean hn
    have lower : (1-f)*(8/15) + f*(13/24) ≤ u := by
      dsimp [f]
      nlinarith only [credit, repair]
    have row := row_retention_chord (r0 := 497/1000) (r1 := 504/1000)
      f0 f1 uUpper rowSplit lower (by norm_num) (by norm_num) path
    exact degree_mean_endpoint_blend h0 h1 rUpper degreeSplit row (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) degree
  · refine ⟨?_, ?_⟩
    · intro shorter
      have credit := mul_le_mul_of_nonneg_right shorter hn
      have lower : (1-f)*(93/170) + f*(19/34) ≤ u := by
        dsimp [f]
        nlinarith only [credit, repair]
      have row := row_retention_chord (r0 := 509/1000) (r1 := 519/1000)
        f0 f1 uUpper rowSplit lower (by norm_num) (by norm_num) path
      exact degree_mean_endpoint_blend h0 h1 rUpper degreeSplit row (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) degree
    · intro moderate
      have credit := mul_le_mul_of_nonneg_right moderate hn
      have lower : (1-f)*(143/270) + f*(29/54) ≤ u := by
        dsimp [f]
        nlinarith only [credit, repair]
      have row := row_retention_chord (r0 := 494/1000) (r1 := 1/2)
        f0 f1 uUpper rowSplit lower (by norm_num) (by norm_num) path
      exact degree_mean_endpoint_blend h0 h1 rUpper degreeSplit row (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) degree

private theorem half_five_degree_mean_integer_retention {n M T K r a R b cap : ℕ}
    (hn : 0 < n) (positive : 0 < M) (tFit : T ≤ n) (active : 4*n ≤ 5*T)
    (upper : K ≤ M) (rowSplit : r+a=K) (degreeSplit : R+b=r)
    (repair : M+T ≤ 2*K) (path : 8*M*a ≤ K^2)
    (capacity : 15*M ≤ 4*cap*n) (degree : 4*cap*T*b ≤ (r-(n-T)*cap)^2) :
    (M ≤ 12*n → 487*M ≤ 1000*R) ∧ (2*M ≤ 17*n → 2002*M ≤ 4000*R) ∧
    (2*M ≤ 27*n → 29*M ≤ 60*R) := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have h0 : (4/5 : ℝ) ≤ (T:ℝ)/n := by
    have fit : (4 : ℝ) * n ≤ 5 * (T:ℝ) := by exact_mod_cast active
    exact (le_div_iff₀ np).mpr (by linarith)
  have h1 : (T : ℝ) / n ≤ 1 := (div_le_one np).mpr (by exact_mod_cast tFit)
  have uUpper : (K:ℝ)/M ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast upper)
  have rUpper : (r:ℝ)/M ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast (show r≤M by omega))
  have rowSplitReal : (r:ℝ)/M + (a:ℝ)/M = (K:ℝ)/M := by
    rw [← add_div]
    congr 1
    exact_mod_cast rowSplit
  have degreeSplitReal : (R:ℝ)/M + (b:ℝ)/M = (r:ℝ)/M := by
    rw [← add_div]
    congr 1
    exact_mod_cast degreeSplit
  have repairReal : 1 + ((n:ℝ)/M)*((T:ℝ)/n) ≤ 2*((K:ℝ)/M) := by
    have bound : (M:ℝ)+T ≤ 2*(K:ℝ) := by exact_mod_cast repair
    have divide := (div_le_div_iff_of_pos_right mp).mpr bound
    convert divide using 1 <;> field_simp [mp.ne',np.ne']
  have pathReal : 8 * ((a:ℝ)/M) ≤ ((K:ℝ)/M)^2 := by
    have bound : (8:ℝ)*M*a ≤ (K:ℝ)^2 := by exact_mod_cast path
    have divide := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<(M:ℝ)^2)).mpr bound
    convert divide using 1 <;> field_simp [mp.ne']
  have slackScaled : (15*M)*(n-T) ≤ (4*n)*((n-T)*cap) := calc
    _ ≤ (4*cap*n)*(n-T) := Nat.mul_le_mul_right _ capacity
    _ = _ := by ring
  have partScaled : (4*n)*(r-(n-T)*cap) ≤ (4*n)*r-(15*M)*(n-T) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.sub_le_sub_left slackScaled _
  have newCharge : 240*M*n*T*b ≤ (4*n*r-15*M*(n-T))^2 := calc
    _ = (15*M)*(16*n*T*b) := by ring
    _ ≤ (4*cap*n)*(16*n*T*b) := Nat.mul_le_mul_right _ capacity
    _ = (4*n)^2*(4*cap*T*b) := by ring
    _ ≤ (4*n)^2*(r-(n-T)*cap)^2 := Nat.mul_le_mul_left _ degree
    _ = ((4*n)*(r-(n-T)*cap))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left partScaled 2
  have truncated : ((4*n*r-15*M*(n-T):ℕ):ℝ) =
      max 0 ((4:ℝ)*n*r-15*M*((n:ℝ)-T)) := by
    have cost : ((15*M*(n-T):ℕ):ℝ) = 15*M*((n:ℝ)-T) := by
      rw [Nat.cast_mul, Nat.cast_sub tFit]
      push_cast
      rfl
    by_cases on : 15*M*(n-T) ≤ 4*n*r
    · have ge : ((15*M*(n-T):ℕ):ℝ) ≤ ((4*n*r:ℕ):ℝ) := by exact_mod_cast on
      rw [cost] at ge
      push_cast at ge
      rw [Nat.cast_sub on, cost, max_eq_right (sub_nonneg.mpr ge)]
      push_cast
      rfl
    · have le : ((4*n*r:ℕ):ℝ) ≤ ((15*M*(n-T):ℕ):ℝ) := by exact_mod_cast (le_of_not_ge on)
      rw [cost] at le
      push_cast at le
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge on), Nat.cast_zero, max_eq_left (sub_nonpos.mpr le)]
  have recast : ((4*n*r-15*M*(n-T):ℕ):ℝ) =
      (4*(n:ℝ)*M)*max 0 ((r:ℝ)/M-(15/4)*(1-(T:ℝ)/n)) := by
    have eq : (4*(n:ℝ)*M)*((r:ℝ)/M-(15/4)*(1-(T:ℝ)/n)) =
        (4:ℝ)*n*r-15*M*((n:ℝ)-T) := by field_simp [mp.ne',np.ne']
    rw [truncated, ← eq, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  have degreeReal : 15*((T:ℝ)/n)*((b:ℝ)/M) ≤
      (max 0 ((r:ℝ)/M-(15/4)*(1-(T:ℝ)/n)))^2 := by
    have bound : (240:ℝ)*M*n*T*b ≤ ((4*n*r-15*M*(n-T):ℕ):ℝ)^2 := by exact_mod_cast newCharge
    rw [recast] at bound
    have divide := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<(4*(n:ℝ)*M)^2)).mpr bound
    convert divide using 1 <;> field_simp [mp.ne',np.ne']
    ring
  have bounds := half_five_degree_mean_retention h0 h1 uUpper rUpper rowSplitReal degreeSplitReal
    repairReal pathReal degreeReal
  constructor
  · intro mean
    have meanReal : (1/12 : ℝ) ≤ (n:ℝ)/M := by
      have bound : (M:ℝ) ≤ 12 * (n:ℝ) := by exact_mod_cast mean
      exact (le_div_iff₀ mp).mpr (by linarith)
    have retained := (le_div_iff₀ mp).mp (bounds.1 meanReal)
    exact_mod_cast (show (487:ℝ)*M ≤ 1000*(R:ℝ) by linarith)
  · refine ⟨?_, ?_⟩
    · intro short
      have inequality : (2:ℝ)*M ≤ 17*(n:ℝ) := by exact_mod_cast short
      have shortReal : (2/17:ℝ) ≤ (n:ℝ)/M := (le_div_iff₀ mp).mpr (by linarith)
      have retained := (le_div_iff₀ mp).mp (bounds.2.1 shortReal)
      exact_mod_cast (show (2002:ℝ)*M ≤ 4000*(R:ℝ) by linarith)
    · intro moderate
      have inequality : (2:ℝ)*M ≤ 27*(n:ℝ) := by exact_mod_cast moderate
      have moderateReal : (2/27:ℝ) ≤ (n:ℝ)/M := (le_div_iff₀ mp).mpr (by linarith)
      have retained := (le_div_iff₀ mp).mp (bounds.2.2 moderateReal)
      exact_mod_cast (show (29:ℝ)*M ≤ 60*(R:ℝ) by linarith)

private theorem regularization_list_frozen_half_five_of_short_degree_mean_or_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mean : 2 * (∑ i, (rows i).length) ≤ 27 * n)
    (charge : let M := ∑ i, (rows i).length
      M ≤ 12 * n ∨ 6000 * frozenLowerPeelCharge n p M ≤ 2897 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  by_cases sparse : 5 * (occupiedRowLabels rows).card ≤ 4 * n
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_half_five_of_four_fifths_occupied_support
        rows simple free hn hp dense long sparse
    exact ⟨v, vFit, q, qFit, clean, simple, allowed, by omega, upper, caps⟩
  let labels := occupiedRowLabels rows
  let T := labels.card
  have tFit : T ≤ n := by simpa only [Fintype.card_fin] using card_le_univ labels
  have tActive : 4 * n ≤ 5 * T := by
    change 4 * n ≤ 5 * (occupiedRowLabels rows).card
    omega
  have nRoom : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
  have three : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  have boundary := oppositePairOverlapPotential_add_first_or_latest_le_mass simple three
  have count := occupied_labels_le_first_or_latest_cells rows
  obtain ⟨kept, sub, unique, keptMass⟩ := exists_partner_repair_of_initial_potential rows simple
  have keptLower : M + T ≤ 2 * (∑ i, (kept i).length) := by
    change M + (occupiedRowLabels rows).card ≤ _
    omega
  have keptUpper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨q, fits, fitted, pathLoss, fittedSimple, fittedFree, fittedUnique, width, split, path, degree⟩ :=
    exists_aligned_path_pieces_with_fitted_budget_and_degrees kept
      (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
      unique hp long keptUpper
  let cropped := restrictListPaths fitted labels (univ : Finset (Fin q))
  have croppedSimple (i : (univ : Finset (Fin q))) : (cropped i).Nodup :=
    restrictListPath_nodup (fittedSimple i.val) labels
  have croppedFree := restrictListPaths_halfFree fittedSimple fittedFree labels (univ : Finset (Fin q))
  have croppedUnique : UniqueOppositePartnersAtVertices cropped := by
    have lift {i j : (univ : Finset (Fin q))} {x : labels} (op : OppositeAtVertex cropped x i j) :
        OppositeAtVertex fitted x.val i.val j.val := by
      obtain ⟨y, ways⟩ := op
      exact ⟨y.val, ways.imp
        (fun h => ⟨restrictListPaths_step (fittedSimple i.val) h.1,
                   restrictListPaths_step (fittedSimple j.val) h.2⟩)
        (fun h => ⟨restrictListPaths_step (fittedSimple j.val) h.1,
                   restrictListPaths_step (fittedSimple i.val) h.2⟩)⟩
    intro x i j k first second
    exact Subtype.ext (fittedUnique (lift first) (lift second))
  have croppedLength (i : (univ : Finset (Fin q))) : (cropped i).length = (fitted i.val).length := by
    have within : (fitted i.val).toFinset ⊆ labels := by
      intro v on
      have fittedOcc : (occurrences (fun i => (fitted i).toFinset) v).Nonempty :=
        ⟨i.val, mem_occurrences.mpr on⟩
      obtain ⟨j, onKept⟩ := card_pos.mp ((card_pos.mpr fittedOcc).trans_le (degree v))
      have valKept := List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp onKept)
      exact mem_occupiedRowLabels.mpr ⟨j, mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset valKept))⟩
    change (restrictListPath (fitted i.val) labels).length = _
    rw [restrictListPath_length (fittedSimple i.val), inter_eq_left.mpr within,
      List.toFinset_card_of_nodup (fittedSimple i.val)]
  have cropMass : (∑ i, (cropped i).length) = ∑ i, (fitted i).length := by
    simp_rw [croppedLength]
    exact (sum_subtype (univ : Finset (Fin q)) (fun _ => Iff.rfl)
      (fun i : Fin q => (fitted i).length)).symm
  have rowFit : Fintype.card (univ : Finset (Fin q)) ≤ p := by
    simpa only [Fintype.card_coe, card_univ, Fintype.card_fin] using fits
  have croppedUpper : (∑ i, (cropped i).length) ≤ M := by rw [cropMass]; omega
  refine half_five_fit_active_vertex_copies cropped croppedSimple croppedFree croppedUnique hn hp nRoom long
    (fun i => (croppedLength i).trans_le (width i.val)) rowFit
    (by simpa only [Fintype.card_coe, T] using (le_rfl : T ≤ T)) tFit croppedUpper ?_
  intro R degreeLoss degreeSplit degreeBound
  rw [cropMass] at degreeSplit degreeBound
  have capacity : 15 * M ≤ 4 * (4 * M / n - 1) * n := by
    have cap := packed_degree_trim_capacity hn nRoom
    have grouped : 4 * ((4 * M / n - 1) * n) = 4 * (4 * M / n - 1) * n := by ring
    rw [grouped] at cap
    omega
  obtain ⟨wide, short, moderate⟩ := half_five_degree_mean_integer_retention hn (hn.trans_le dense) tFit tActive
    keptUpper split degreeSplit keptLower path capacity degreeBound
  let d := (M - 1) / (4 * n)
  let l := (M - 1) / (4 * p)
  have degreePay : 4 * (n * d) ≤ M := calc
    _ = d * (4 * n) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have rowPay : 4 * (p * l) ≤ M := calc
    _ = l * (4 * p) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  change M + 2000 * (n * d + p * l) ≤ 2000 * R
  by_cases first : 2 * M ≤ 17 * n
  · have paid := short first
    omega
  · rcases charge with shortMean | fee
    · have wide := wide shortMean
      have dCap : d ≤ 2 := by
        apply Nat.lt_succ_iff.mp
        exact (Nat.div_lt_iff_lt_mul (show 0 < 4 * n by omega)).mpr (by omega)
      have scaled := Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left n dCap)
      have factor : 17 * (n * 2) = 2 * (17 * n) := by ring
      rw [factor] at scaled
      omega
    · have retained := moderate mean
      change 6000 * (n * d + p * l) ≤ 2897 * M at fee
      omega

/-- When the original mean vertex degree is at most twelve, the latest
incidences and the active degree trim fit both original budgets. -/
theorem regularization_list_frozen_half_five_of_short_degree_mean {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mean : (∑ i, (rows i).length) ≤ 12 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_short_degree_mean_or_charge rows simple free hn hp dense long
    (by omega) (Or.inl mean)

/-- Exact rounded peeling charges extend the mean degree range. -/
theorem regularization_list_frozen_half_five_of_moderate_degree_mean_and_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mean : 2 * (∑ i, (rows i).length) ≤ 27 * n)
    (fee : let M := ∑ i, (rows i).length
      6000 * frozenLowerPeelCharge n p M ≤ 2897 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_short_degree_mean_or_charge rows simple free hn hp dense long
    mean (Or.inr fee)

/-- Short mean degree cleaning for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_short_degree_mean {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (mean : (∑ i, (rows i).length) ≤ 12 * n) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_short_degree_mean rows
        (fun i => (valid i).2) free hn hp dense long mean)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- Moderate mean degree cleaning for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_moderate_degree_mean_and_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (mean : 2 * (∑ i, (rows i).length) ≤ 27 * n)
    (fee : let M := ∑ i, (rows i).length
      6000 * frozenLowerPeelCharge n p M ≤ 2897 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_moderate_degree_mean_and_charge rows
        (fun i => (valid i).2) free hn hp dense long mean fee)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
