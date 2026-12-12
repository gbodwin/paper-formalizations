import OnlineReachabilityPreservers.HalfSixBudgetedDegree
import OnlineReachabilityPreservers.DensityRectanglePathCleaning
import OnlineReachabilityPreservers.LayerSupportGluing
import OnlineReachabilityPreservers.LocalAverageCleaning
import OnlineReachabilityPreservers.HalfAllLiteralCapacity

/-! Half-six cleaning at output averages using a single row-length scale. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Splitting vertices turns an upper bound on row lengths relative to
the occupied rows' mean into weak uniformity on both sides. -/
theorem halfSix_weak_uniform_of_row_bound {n p : ℕ} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length)
    (small : ∀ i, (univ.filter fun j => rows j ≠ []).card * (rows i).length ≤
      2 * ∑ j, (rows j).length) :
    let M := ∑ j, (rows j).length
    ∃ v ≤ n, ∃ out : Fin p → List (Fin v),
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) 6 ∧
      M ≤ 30 * (∑ i, (out i).length) ∧ (∀ i, (out i).length ≤ (rows i).length) ∧
      ProjectionWeakUniform (pieceIncidences out univ) Prod.fst 64 ∧
      ProjectionWeakUniform (pieceIncidences out univ) Prod.snd 64 := by
  intro M
  change n ≤ M at dense
  let D := 2*M/n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have bottom : M ≤ n * D := by
    have := Nat.mod_add_div (2*M) n
    have := Nat.mod_lt (2*M) hn
    unfold D
    omega
  have room : M / D ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self M D).trans bottom) pos
  obtain ⟨size,A,copies,fit,sub,nd,ok,_,cap,mass⟩ :=
    exists_half_six_budgeted_degree_split rows simple free pos
  let e := Fintype.equivFin A
  let out (i : Fin p) := (copies i).map e
  have outSimple (i) : (out i).Nodup := (nd i).map e.injective
  have allowed : HalfBridgeFree (Before out) 6 :=
    localOrderAdmissible_map_vertex_embedding (half := true) (k := 6) copies nd e.toEmbedding ok
  have len (i) : (out i).length ≤ (rows i).length := by
    simpa only [out,List.length_map] using (sub i).length_le
  let K := ∑ i, (out i).length
  have lower : M ≤ 30*K := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← Nat.mul_assoc]
    have h : 10 * (n + 2*(M/D)) ≤ n*30 := by omega
    have eq : K = ∑ i, (copies i).length := by simp only [K,out,List.length_map]
    rw [eq]
    exact (Nat.mul_le_mul_left n (Nat.le_add_right M _)).trans
      (mass.trans (Nat.mul_le_mul_right _ h))
  let T := pieceIncidences out univ
  have count : T.card = K := pieceIncidences_card outSimple univ
  have support : T.image Prod.fst ⊆ univ.filter (fun j => rows j ≠ []) := by
    intro i h
    obtain ⟨⟨j,z⟩,hit,rfl⟩ := mem_image.mp h
    have on : z ∈ out j := (mem_pieceIncidences.mp hit).2
    have positive := (List.length_pos_of_mem on).trans_le (len j)
    exact mem_filter.mpr ⟨mem_univ _,List.length_pos_iff.mp positive⟩
  refine ⟨_,by simpa only [Fintype.card_coe] using fit,out,outSimple,allowed,lower,len,?_,?_⟩
  · intro i
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (outSimple i),count]
    refine ((Nat.mul_le_mul (card_le_card support) (len i)).trans (small i)).trans ?_
    change 2 * M ≤ 64 * K
    omega
  · intro z
    rw [projectionFiberCard_vertex,count]
    have degree : occurrences (fun i => (out i).toFinset) z =
        occurrences (fun i => (copies i).toFinset) (e.symm z) := by
      ext i
      simp only [mem_occurrences,List.mem_toFinset,out,List.mem_map]
      constructor
      · rintro ⟨a,ha,rfl⟩
        rwa [e.symm_apply_apply]
      · exact fun h => ⟨e.symm z,h,e.apply_symm_apply z⟩
    rw [degree]
    have bound : (T.image Prod.snd).card ≤ n :=
      (card_le_univ _).trans (by simpa only [Fintype.card_fin,Fintype.card_coe] using fit)
    refine (Nat.mul_le_mul bound (cap _)).trans ((Nat.mul_div_le (2*M) n).trans ?_)
    omega

/-- Keeping a fixed fraction of the mass in rows of controlled upper
length suffices for a constant factor at the output averages. The row
and vertex budgets here are the original budgets. -/
theorem regularization_list_output_average_half_six_of_row_mean {n p M c : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (retained : M ≤ c * ∑ j, (rows j).length) (upper : (∑ j, (rows j).length) ≤ M)
    (small : ∀ i, (univ.filter fun j => rows j ≠ []).card * (rows i).length ≤
      2 * ∑ j, (rows j).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*c)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  have cp : 0 < c := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at retained; omega
  by_cases low : M ≤ (768000*c)*max n p
  · exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long low
  have high : 768000 * max n p < ∑ i, (rows i).length := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [← mul_assoc,mul_comm c]
    exact (lt_of_not_ge low).trans_le retained
  have enough : n ≤ ∑ i, (rows i).length := by omega
  obtain ⟨v,fit,out,nd,ok,mass,len,weakR,weakV⟩ :=
    halfSix_weak_uniform_of_row_bound rows simple free hn enough small
  let T := pieceIncidences out univ
  have count : T.card = ∑ i, (out i).length := pieceIncidences_card nd univ
  have large : 25600 * max n p ≤ T.card := by omega
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  have mean {U : Type} [DecidableEq U] [Fintype U] (f : Fin p × Fin v → U)
      (bound : Fintype.card U ≤ max n p) : 25600 ≤ (T.card : ℝ) / (T.image f).card := by
    have pos := card_pos.mpr (nonempty.image f)
    apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr
    exact_mod_cast (Nat.mul_le_mul_left 25600 ((card_le_univ _).trans bound)).trans large
  have floor : M ≤ (30*c)*T.card := by
    rw [count,mul_comm 30 c,mul_assoc]
    exact retained.trans (Nat.mul_le_mul_left _ mass)
  have ceiling : T.card ≤ M := count.le.trans ((sum_le_sum fun i _ => len i).trans upper)
  obtain ⟨a,hv,b,hp',clean,valid,allowed,lower,cap,caps⟩ :=
    exists_output_caps_from_weak_incidence_region (k := 6) true out nd ok T (Subset.refl _)
      nonempty (by positivity : 0 < 30*c) floor ceiling weakR weakV
      (mean Prod.fst (by rw [Fintype.card_fin]; omega))
      (mean Prod.snd (by rw [Fintype.card_fin]; omega))
  refine ⟨a,hv.trans fit,b,hp',clean,valid,allowed,lower.trans (Nat.mul_le_mul_right _ ?_),cap,caps⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

/-- The scale count only uses an upper bound on the actual row lengths. -/
theorem exists_capped_row_scale {D n p : ℕ} (rows : Fin p → List (Fin n))
    (cap : ∀ i, (rows i).length ≤ D) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      M ≤ 2 * (Nat.log 2 (2*p*D/M) + 1) * (∑ j, (kept j).length) ∧
      (∀ i, (univ.filter fun j => kept j ≠ []).card * (kept i).length ≤
        2 * ∑ j, (kept j).length) := by
  intro M
  change 0 < M at positive
  let d (i : Fin p) := (rows i).length
  have hp : 0 < p := by
    by_contra! h
    have : p = 0 := by omega
    subst p
    simp [M] at positive
  let S := univ.filter fun i => M ≤ 2*p*d i
  let T := univ.filter fun i => ¬ M ≤ 2*p*d i
  have light : 2 * (∑ i ∈ T, d i) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,mul_comm p 2,mul_sum]
    refine le_trans (b := ∑ _i ∈ T, M) (sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le) ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ T)
  have total : (∑ i ∈ S, d i) + (∑ i ∈ T, d i) = M :=
    sum_filter_add_sum_filter_not univ (fun i => M ≤ 2*p*d i) d
  let band (i : Fin p) := Nat.log 2 (2*p*d i / M)
  let N := Nat.log 2 (2*p*D/M)+1
  let group (j : ℕ) := S.filter fun i => band i = j
  let mass (j : ℕ) := ∑ i ∈ group j, d i
  have index (i) (_ : i ∈ S) : band i ∈ range N := by
    have bound : d i ≤ D := cap i
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (Nat.div_le_div_right (Nat.mul_le_mul_left (2*p) bound))))
  obtain ⟨j,_,best⟩ := exists_max_image (range N) mass (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have heavy : (∑ i ∈ S, d i) ≤ N * mass j := by
    calc
      _ = ∑ b ∈ range N, mass b := (sum_fiberwise_of_maps_to index d).symm
      _ ≤ ∑ _b ∈ range N, mass j := sum_le_sum best
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  let kept (i : Fin p) := if i ∈ group j then rows i else []
  have eq : (∑ i, (kept i).length) = mass j := by
    simp only [kept,apply_ite List.length,List.length_nil,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
  refine ⟨kept,fun i => ?_,?_,fun i => ?_⟩
  · unfold kept
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _
  · rw [eq,mul_assoc]
    change M ≤ 2 * (N * mass j)
    omega
  · rw [eq]
    have support : univ.filter (fun i => kept i ≠ []) ⊆ group j := by
      intro a h
      by_contra off
      exact (mem_filter.mp h).2 (ite_eq_right off)
    refine (Nat.mul_le_mul_right _ (card_le_card support)).trans ?_
    rw [← smul_eq_mul,← sum_const]
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    by_cases hi : i ∈ group j
    · rw [show kept i = rows i from ite_eq_left hi]
      have bpos : 0 < 2*p*d b/M := Nat.div_pos (mem_filter.mp (mem_filter.mp hb).1).2 positive
      have floor := (Nat.le_div_iff_mul_le positive).mp (Nat.pow_log_le_self 2 bpos.ne')
      have ceil := (Nat.div_lt_iff_lt_mul positive).mp
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*p*d i/M))
      change 2 ^ band b * M ≤ 2*p*d b at floor
      change 2*p*d i < 2^(band i + 1)*M at ceil
      rw [(mem_filter.mp hb).2] at floor
      rw [(mem_filter.mp hi).2,pow_succ,mul_comm (2^j),mul_assoc 2 (2^j) M] at ceil
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by omega)
      change 2*p*d i ≤ 2*p*(2*d b)
      rw [mul_left_comm (2*p) 2]
      omega
    · simp [kept,hi]

/-- Discard rows below half the mean and choose the heaviest dyadic
class by scaled length. The number of classes depends on the inverse
density, even if many row indices are empty. -/
theorem exists_dense_row_scale {n p : ℕ} (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      M ≤ 2 * (Nat.log 2 (2*p*n/M) + 1) * (∑ j, (kept j).length) ∧
      (∀ i, (univ.filter fun j => kept j ≠ []).card * (kept i).length ≤
        2 * ∑ j, (kept j).length) := by
  apply exists_capped_row_scale rows _ positive
  intro i
  simpa only [List.toFinset_card_of_nodup (simple i),Fintype.card_fin] using
    card_le_univ (rows i).toFinset

/-- One logarithm of inverse density suffices at half cutoff six.
The four bounds use the averages of the output. -/
theorem regularization_list_output_average_half_six_single_log {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (1536000*(Nat.log 2 (2*p*n/M)+1))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card simple univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases large : max n p ≤ M
  · obtain ⟨kept,sub,lower,small⟩ := exists_dense_row_scale rows simple positive
    have ok : HalfBridgeFree (Before kept) 6 :=
      localOrderAdmissible_of_sublist (half := true) simple sub free
    have cap : (∑ j, (kept j).length) ≤ M := sum_le_sum fun j _ => (sub j).length_le
    have result := regularization_list_output_average_half_six_of_row_mean kept
      (fun j => (sub j).nodup (simple j)) ok hn hp ((le_max_left n p).trans large)
      ((le_max_right n p).trans large) lower cap small
    rw [← mul_assoc 768000 2] at result
    exact result
  · have bound : M ≤ 1 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,clean,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 6) true
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left _ _),q,hq.trans (min_le_left _ _),clean,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ (by omega)),cap,caps⟩

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_half_six_single_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 6 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ (1536000*(Nat.log 2 (2*p*n/M)+1))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p 6 true hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_half_six_single_log
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_half_six_single_log {n p : ℕ}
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
        M ≤ (18*(1536000*(Nat.log 2 (2*p*n/M)+1)))*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have feasible := (literal_half_feasible_iff_of_four_le (k := 6) (by decide)).mpr capacity
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 6) true hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by decide) hn hp dense
      (fun _ => regularization_list_output_average_half_six_single_log
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
