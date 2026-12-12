import OnlineReachabilityPreservers.DenseScoreExamples
import OnlineReachabilityPreservers.LiteralCompletion

/-! Original-average cleaning near dense score records in either mode. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p k M H N P : ℕ} {half : Bool}

private theorem trim_axis {E : Type*} (T : Finset E) (f : E → Fin N) (size : 128*N ≤ 129*n) :
    ∃ U ⊆ T, (U.image f).card ≤ n ∧ 128*T.card ≤ 129*U.card := by
  obtain ⟨A,_,bound,keep⟩ := trim_weights_ratio (univ : Finset (Fin N))
    (projectionFiberCard T f) (by decide : 128 ≤ 129)
    (by simpa using size : 128*(univ : Finset (Fin N)).card ≤ 129*n)
  let U := T.filter fun x => f x ∈ A
  have sub : U.image f ⊆ A := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  refine ⟨U,filter_subset _ _,(card_le_card sub).trans bound,?_⟩
  unfold projectionFiberCard at keep
  rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at keep
  simpa [U] using keep

private theorem scaled_stripe {t u a b : ℕ} (pb : 0 < b) (fit : 128*N ≤ 129*n)
    (trim : 128^2*t ≤ 129^2*u)
    (bound : u^10*(b*n)^3 ≤ M^10*(b*a)^3) :
    128^23*t^10*N^3 ≤ 129^23*M^10*a^3 := by
  have h : u^10*n^3 ≤ M^10*a^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^3 by positivity)
    rwa [mul_pow,mul_pow,mul_left_comm,mul_left_comm (M^10)] at bound
  calc
    _ = (128^2*t)^10*(128*N)^3 := by ring
    _ ≤ (129^2*u)^10*(129*n)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left trim _) (Nat.pow_le_pow_left fit _)
    _ = 129^23*(u^10*n^3) := by ring
    _ ≤ _ := by rw [mul_assoc (129^23)]; exact Nat.mul_le_mul_left _ h

private theorem near_stripes (hn : 0 < n) (hp : 0 < p)
    (vn : 128*N ≤ 129*n) (rp : 128*P ≤ 129*p)
    (paths : Fin P → List (Fin N)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (large : 64*(n+p) ≤ H) (record : DenseScoreRecord half k n p M) (mass : M ≤ H)
    (T : Finset (Fin P × Fin N)) (sub : T ⊆ pieceIncidences paths univ) (heavy : H < 4*T.card) :
    128^23*T.card^10*P^3 ≤ 129^23*H^10*(T.image Prod.fst).card^3 ∧
    128^23*T.card^10*N^3 ≤ 129^23*H^10*(T.image Prod.snd).card^3 := by
  obtain ⟨S,st,v,first⟩ := trim_axis T Prod.snd vn
  obtain ⟨U,us,q,second⟩ := trim_axis S Prod.fst rp
  have trim : 128^2*T.card ≤ 129^2*U.card := by linarith
  have rich : 8*(n+p) < U.card := by norm_num at trim; omega
  have hit : U.Nonempty := card_pos.mp (by omega)
  have va := (card_le_card (image_mono Prod.snd us)).trans v
  obtain ⟨rows,ss,ok,total⟩ := power_restrict_incidences paths simple allowed U (us.trans (st.trans sub))
  have high := record _ va _ q (card_pos.mpr (hit.image Prod.snd)) (card_pos.mpr (hit.image Prod.fst))
    rows ss ok (by omega)
  rw [total] at high
  have cap := high.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left mass 10))
  constructor
  · exact scaled_stripe hn rp trim (cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul va (card_le_card (image_mono Prod.fst (us.trans st)))) _)))
  · rw [mul_comm n p,mul_comm (U.image Prod.snd).card] at cap
    exact scaled_stripe hp vn trim (cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul q (card_le_card (image_mono Prod.snd (us.trans st)))) _)))

private theorem near_amgm {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (le : z^10 ≤ u^7*v^3) : 10*z ≤ 7*u+3*v := by
  have bound := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num : (0:ℝ) ≤ 3/10) hu hv (by norm_num)
  have hz : z ≤ u^(7/10:ℝ)*v^(3/10:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hu,← Real.rpow_mul_natCast hv]
    norm_num
    exact le
  linarith

private theorem near_tangent {T a : ℕ} (le : 128^23*T^10*N^3 ≤ 129^23*M^10*a^3) :
    200*T*N ≤ 49*M*N+780*M*a := by
  have upper : (20*T*N)^10 ≤ (7*M*N)^7*(260*M*a)^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 128^23 by positivity)
    calc
      _ = (20^10*N^7)*(128^23*T^10*N^3) := by ring
      _ ≤ (20^10*N^7)*(129^23*M^10*a^3) := Nat.mul_le_mul_left _ le
      _ = (20^10*129^23)*(N^7*M^10*a^3) := by ring
      _ ≤ (128^23*7^7*260^3)*(N^7*M^10*a^3) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have h : 10*(20*T*N) ≤ 7*(7*M*N)+3*(260*M*a) := by
    exact_mod_cast near_amgm (u := ↑(7*M*N)) (v := ↑(260*M*a)) (z := ↑(20*T*N))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast upper)
  linarith

private theorem near_excess {E : Type*} {N : ℕ} (S : Finset E) (f : E → Fin N)
    (pos : 0 < N) (large : 10*N ≤ M)
    (bound : ∀ T ⊆ S, M < 4*T.card → 128^23*T.card^10*N^3 ≤ 129^23*M^10*(T.image f).card^3) :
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
  have tangent := near_tangent ((bound T (filter_subset _ _) (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card sub) 3)))
  have width : 39*M ≤ 10*D*N := by
    have floor : 4*M < (D+1)*N := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self D)
    linarith
  apply Nat.le_of_mul_le_mul_right _ pos
  change 4*(∑ i, (projectionFiberCard S f i-D))*N ≤ M*N
  rw [← eq] at tangent
  linarith [Nat.mul_le_mul_right A.card width,Nat.zero_le (M*N)]

/-- Clipping is stable under a small increase in both budgets
for every input whose mass is at least the original record mass. -/
theorem near_record_clipping (hn : 0 < n) (hp : 0 < p) (hN : 0 < N) (hP : 0 < P)
    (vn : 128*N ≤ 129*n) (rp : 128*P ≤ 129*p)
    (paths : Fin P → List (Fin N)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (record : DenseScoreRecord half k n p M) (large : 64*(n+p) ≤ M)
    (mass : M ≤ ∑ i, (paths i).length) :
    let H := ∑ i, (paths i).length
    let L := 4*H/P
    let D := 4*H/N
    2*(listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ H := by
  intro H L D
  have bound := near_stripes hn hp vn rp paths simple allowed (large.trans mass) record mass
  change M ≤ H at mass
  have rows : 4*listLengthExcess paths L ≤ H := by
    have h := near_excess (pieceIncidences paths univ) Prod.fst hP
      (by omega : 10*P ≤ H) (fun T s b => (bound T s b).1)
    simpa only [listLengthExcess,L,projectionFiberCard_row,List.toFinset_card_of_nodup (simple _)] using h
  have cols : 4*listDegreeExcess paths D ≤ H := by
    have h := near_excess (pieceIncidences paths univ) Prod.snd hN
      (by omega : 10*N ≤ H) (fun T s b => (bound T s b).2)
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

/-- Exact literal maximum and distinct output at its starting averages. -/
def LiteralFrozenAt (half : Bool) (k N P B : ℕ) : Prop :=
  ∃ paths : Fin P → List (Fin N), Function.Injective paths ∧
    (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ localOrderAdmissible half k paths ∧
    (∀ other : Fin P → List (Fin N), Function.Injective other →
      (∀ i, other i ≠ [] ∧ (other i).Nodup) → localOrderAdmissible half k other →
      (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
    let H := ∑ i, (paths i).length
    B ≤ H ∧ ∃ v ≤ N, ∃ q ≤ P, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ H ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ H ∧ frozenListCaps N P H clean

private theorem near_room (hp : 0 < p) (long : 256*p ≤ M)
    (cube : M^3 ≤ 1024*(n*p)^2) (reserve : 257*n ≤ 256*N) (rp : 128*P ≤ 129*p) :
    P-p ≤ (N-n)+max (2*((N-n)-1)) ((N-n)^2/4) := by
  have small : 16384*p ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 1024*p^2 by positivity)
    calc
      _ = (256*p)^3 := by ring
      _ ≤ M^3 := Nat.pow_le_pow_left long _
      _ ≤ _ := cube.trans_eq (by ring)
  have fit := Nat.pow_le_pow_left (show n ≤ 256*(N-n) by omega) 2
  rw [mul_pow] at fit
  norm_num at fit
  omega

/-- Leave vertices for new rows so that a nearby literal maximum
can still be compared with the dense indexed record. -/
theorem near_literal_record (three : 3 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (paths : Fin p → List (Fin n)) (dist : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (ok : localOrderAdmissible half k paths)
    (mass : (∑ i, (paths i).length) = M)
    (record : DenseScoreRecord half k n p M) (high : 256*n ≤ M) (long : 256*p ≤ M)
    (reserve : 257*n ≤ 256*N) (vn : 128*N ≤ 129*n) (lo : p ≤ P) (rp : 128*P ≤ 129*p) :
    LiteralFrozenAt half k N P M := by
  have free : HalfBridgeFree (SourceAudit.BeforeIn paths) k := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn paths) k from ok).halfFree
    · exact ok
  have cube := (half_three_mass_cubic_or_linear paths (fun i => (valid i).2) free three).resolve_left
    (by omega)
  rw [mass] at cube
  obtain ⟨out,inj,good,legal,total⟩ := literal_completion paths dist valid ok
    (show n ≤ N by omega) lo (near_room hp long cube reserve rp)
  have hN : 0 < N := by omega
  have hP := hp.trans_le lo
  obtain ⟨best,bi,bv,bo,top,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) half hP ⟨out,inj,good,legal⟩
  have lower : M ≤ ∑ i, (best i).length := (show M ≤ ∑ i, (out i).length by omega).trans
    (top out inj good legal)
  have clipping := near_record_clipping hn hp hN hP vn rp best (fun i => (bv i).2)
    bo record (by omega) lower
  obtain ⟨v,hv,q,hq,clean,ci,ne,ss,ad,keep,under,caps⟩ :=
    regularization_list_frozen_distinct_of_sequential_clipping_half_mass best bi bv bo
      (by omega) hN hP dense clipping
  exact ⟨best,bi,bv,bo,top,lower,v,hv,q,hq,clean,ci,fun i => ⟨ne i,ss i⟩,ad,keep,under,caps⟩

/-- Both exclusion modes admit whole rectangles with large original
averages. These are selected budgets and the two modes use their
respective literal maxima. -/
theorem literal_frozen_large_rectangles (half : Bool) {r w : ℕ}
    (three : 3 ≤ k) (pr : 512 ≤ r) (pw : 129 ≤ w) (big : 2^90*r^11 ≤ w^2) :
    ∃ n ≤ w^6, ∃ p ≤ w^6, r ≤ n ∧ r ≤ p ∧
      ∀ N P : ℕ, 257*n ≤ 256*N → 128*N ≤ 129*n → p ≤ P → 128*P ≤ 129*p →
        LiteralFrozenAt half k N P (r*w^6) := by
  obtain ⟨n,hn,p,hp,pn,pp,paths,dist,valid,ok,_,mass,record,_⟩ :=
    large_dense_score_frozen half three (by omega : 64 ≤ r) pw big
  let H := ∑ i, (paths i).length
  change r*w^6 ≤ H at mass
  have lowN := (Nat.mul_le_mul_left r hn).trans mass
  have lowP := (Nat.mul_le_mul_left r hp).trans mass
  have cap : H ≤ p*n := calc
    _ ≤ ∑ _i : Fin p, n := sum_le_sum fun i _ => by
      rw [← List.toFinset_card_of_nodup (valid i).2]
      simpa using card_le_univ (paths i).toFinset
    _ = _ := by simp
  refine ⟨n,hn,p,hp,Nat.le_of_mul_le_mul_right ((lowP.trans cap).trans_eq (mul_comm p n)) pp,
    Nat.le_of_mul_le_mul_right (lowN.trans cap) pn,?_⟩
  intro N P reserve vn lo rp
  have high := (Nat.mul_le_mul_right n (show 256 ≤ r by omega)).trans lowN
  have long := (Nat.mul_le_mul_right p (show 256 ≤ r by omega)).trans lowP
  obtain ⟨best,bi,bv,bo,top,lower,out⟩ := near_literal_record three pn pp paths dist valid ok
    rfl record high long reserve vn lo rp
  exact ⟨best,bi,bv,bo,top,mass.trans lower,out⟩

end OnlineReachabilityPreservers
