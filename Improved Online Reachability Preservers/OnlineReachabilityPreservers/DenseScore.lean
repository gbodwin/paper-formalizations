import Mathlib.Analysis.MeanInequalities
import OnlineReachabilityPreservers.PowerProjection
import OnlineReachabilityPreservers.FrozenCappedSubrowMargin

/-! Original-average cleaning at dense normalized maxima. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p k M : ℕ} {half : Bool}

/-- Ignore the linear regime when comparing the normalized powers. -/
def DenseScoreRecord (half : Bool) (k n p M : ℕ) : Prop :=
  ∀ v ≤ n, ∀ q ≤ p, 0 < v → 0 < q → ∀ rows : Fin q → List (Fin v),
    (∀ i, (rows i).Nodup) → localOrderAdmissible half k rows →
    8*(v+q) < ∑ i, (rows i).length →
    (∑ i, (rows i).length)^10 * (n*p)^3 ≤ M^10 * (v*q)^3

private theorem tenth_amgm {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (le : z^10 ≤ u^7*v^3) : 10*z ≤ 7*u+3*v := by
  have bound := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num : (0:ℝ) ≤ 3/10) hu hv (by norm_num)
  have hz : z ≤ u^(7/10:ℝ)*v^(3/10:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hu,← Real.rpow_mul_natCast hv]
    norm_num
    exact le
  linarith

private theorem dense_score_tangent {T N a : ℕ} (le : T^10*N^3 ≤ M^10*a^3) :
    30*T*N ≤ 7*M*N+117*M*a := by
  have upper : (30*T*N)^10 ≤ (10*M*N)^7*(390*M*a)^3 := calc
    _ = (30^10*N^7)*(T^10*N^3) := by ring
    _ ≤ (30^10*N^7)*(M^10*a^3) := Nat.mul_le_mul_left _ le
    _ ≤ ((10^7*390^3)*N^7)*(M^10*a^3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by ring
  have h : 10*(30*T*N) ≤ 7*(10*M*N)+3*(390*M*a) := by
    exact_mod_cast tenth_amgm (u := ↑(10*M*N)) (v := ↑(390*M*a)) (z := ↑(30*T*N))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast upper)
  linarith

private theorem dense_score_excess {E : Type*} {N : ℕ} (S : Finset E) (f : E → Fin N)
    (pos : 0 < N) (large : 10*N ≤ M)
    (bound : ∀ T ⊆ S, M < 4*T.card → T.card^10*N^3 ≤ M^10*(T.image f).card^3) :
    4*(∑ i, (projectionFiberCard S f i-4*M/N)) ≤ M := by
  classical
  let D := 4*M/N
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
  by_cases small : 4*T.card ≤ M
  · unfold D at eq
    omega
  have sub : T.image f ⊆ A := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  have tangent := dense_score_tangent ((bound T (filter_subset _ _) (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card sub) 3)))
  have width : 39*M ≤ 10*D*N := by
    have floor : 4*M < (D+1)*N := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self D)
    linarith
  apply Nat.le_of_mul_le_mul_right _ pos
  change 4*(∑ i, (projectionFiberCard S f i-D))*N ≤ M*N
  rw [← eq] at tangent
  linarith [Nat.mul_le_mul_right A.card width,Nat.zero_le (M*N)]

private theorem dense_projection {a b N t : ℕ} (pos : 0 < b) (le : a ≤ b)
    (h : t^10*(b*N)^3 ≤ M^10*(a*p)^3) : t^10*N^3 ≤ M^10*p^3 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^3 by positivity)
  rw [mul_pow,mul_pow,mul_left_comm,mul_left_comm (M^10)] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))

theorem dense_score_stripes (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (large : 32*(n+p) ≤ M) (record : DenseScoreRecord half k n p M)
    (T : Finset (Fin p × Fin n)) (sub : T ⊆ pieceIncidences paths univ) (heavy : M < 4*T.card) :
    T.card^10*p^3 ≤ M^10*(T.image Prod.fst).card^3 ∧
    T.card^10*n^3 ≤ M^10*(T.image Prod.snd).card^3 := by
  have hit : T.Nonempty := card_pos.mp (by omega)
  have v : (T.image Prod.snd).card ≤ n := by simpa using card_le_univ (T.image Prod.snd)
  have q : (T.image Prod.fst).card ≤ p := by simpa using card_le_univ (T.image Prod.fst)
  obtain ⟨rows,ss,ok,mass⟩ := power_restrict_incidences paths simple allowed T sub
  have h := record _ v _ q (card_pos.mpr (hit.image Prod.snd)) (card_pos.mpr (hit.image Prod.fst))
    rows ss ok (by omega)
  rw [mass] at h
  refine ⟨dense_projection hn v h,dense_projection hp q ?_⟩
  rwa [mul_comm p n,mul_comm (T.image Prod.fst).card]

/-- The two clipping losses together consume at most half the original mass. -/
theorem dense_score_clipping (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (large : 32*(n+p) ≤ M) (record : DenseScoreRecord half k n p M) :
    let L := 4*M/p
    let D := 4*M/n
    2*(listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ M := by
  intro L D
  have bound := dense_score_stripes hn hp paths simple allowed large record
  have rows : 4*listLengthExcess paths L ≤ M := by
    have h := dense_score_excess (pieceIncidences paths univ) Prod.fst hp
      (by omega : 10*p ≤ M) (fun T s b => (bound T s b).1)
    simpa only [listLengthExcess,L,projectionFiberCard_row,List.toFinset_card_of_nodup (simple _)] using h
  have cols : 4*listDegreeExcess paths D ≤ M := by
    have h := dense_score_excess (pieceIncidences paths univ) Prod.snd hn
      (by omega : 10*n ≤ M) (fun T s b => (bound T s b).2)
    simpa only [listDegreeExcess,D,projectionFiberCard_vertex] using h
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

private theorem dense_loss_linear {a b m : ℕ} (split : a+b=m) (d : ℕ) :
    m^(d+1) ≤ a^(d+1)+(d+1)*b*m^d := by
  induction d with
  | zero => simpa using split.symm.le
  | succ d ih =>
    calc
      m^(d+1+1) = m^(d+1)*m := pow_succ _ _
      _ ≤ (a^(d+1)+(d+1)*b*m^d)*m := Nat.mul_le_mul_right _ ih
      _ = a^(d+1+1)+a^(d+1)*b+(d+1)*b*m^(d+1) := by rw [← split]; ring
      _ ≤ a^(d+1+1)+m^(d+1)*b+(d+1)*b*m^(d+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) _) _
      _ = _ := by ring

private theorem no_short_row {a b q : ℕ} (hp : 0 < p) (large : 32*p ≤ M)
    (split : a+b=M) (few : q+1 ≤ p) (bound : a^10*p^3 ≤ M^10*q^3) : 2 ≤ b := by
  have budget : a^10*p + M^10 ≤ M^10*p := by
    have le : a^10*p ≤ M^10*q := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
      calc
        _ = a^10*p^3 := by ring
        _ ≤ M^10*q^3 := bound
        _ = M^10*q*q^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    exact (Nat.add_le_add_right le _).trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ few)
  have diff := Nat.mul_le_mul_right p (dense_loss_linear split 9)
  rw [add_mul] at diff
  have remain : M^10 ≤ 10*b*M^9*p := Nat.le_of_add_le_add_left (budget.trans diff)
  have low : M ≤ 10*p*b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < M by omega) (n := 9))
    exact (show M*M^9 = M^10 by ring).trans_le (remain.trans_eq (by ring))
  by_contra! h
  have := Nat.mul_le_mul_left (10*p) (show b ≤ 1 by omega)
  omega

/-- At a sufficiently dense record every indexed maximizer is literal.
Clipping and peeling give distinct rows at the original averages. -/
theorem dense_score_frozen (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (large : 32*(n+p) ≤ ∑ i, (paths i).length)
    (record : DenseScoreRecord half k n p (∑ i, (paths i).length)) :
    let H := ∑ i, (paths i).length
    Function.Injective paths ∧ (∀ i, paths i ≠ []) ∧
    ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i ≠ []) ∧
      (∀ i, (rows i).Nodup) ∧ localOrderAdmissible half k rows ∧
      H ≤ 8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length) ≤ H ∧ frozenListCaps n p H rows := by
  intro H
  let S := pieceIncidences paths univ
  have equal : S.card = H := pieceIncidences_card simple univ
  change 32*(n+p) ≤ H at large
  have lengths (i : Fin p) : 2 ≤ (paths i).length := by
    let T := S.filter fun x => x.1 ≠ i
    have split : T.card+(paths i).length = H := by
      have eq : T.card + projectionFiberCard S Prod.fst i = S.card := by
        simpa [T,projectionFiberCard,add_comm] using
          card_filter_add_card_filter_not (s := S) (fun x => x.1 = i)
      simpa only [S,projectionFiberCard_row,List.toFinset_card_of_nodup (simple _)] using eq.trans equal
    by_cases heavy : H < 4*T.card
    · have sub : T.image Prod.fst ⊆ univ.erase i := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
      have count : (T.image Prod.fst).card+1 ≤ p :=
        (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
          ((card_erase_add_one (mem_univ i)).trans (by simp))
      exact no_short_row hp (by omega) split count
        (dense_score_stripes hn hp paths simple allowed large record T (filter_subset _ _) heavy).1
    omega
  have free : HalfBridgeFree (SourceAudit.BeforeIn paths) k := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn paths) k from allowed).halfFree
    · exact allowed
  have dist := nontrivial_halfFree_paths_injective simple lengths two free
  have ne (i : Fin p) : paths i ≠ [] := fun h => by have := lengths i; simp [h] at this
  exact ⟨dist,ne,regularization_list_frozen_distinct_of_sequential_clipping_half_mass paths dist
    (fun i => ⟨ne i,simple i⟩) allowed two hn hp (show n ≤ H by omega)
    (dense_score_clipping hn hp paths simple allowed large record)⟩

end OnlineReachabilityPreservers
