import OnlineReachabilityPreservers.FixedVertexFrozen

/-! Entire rectangles of exact budgets at the original averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k X M q v : ℕ}

/-- The maximizer and the cleaned system may depend on both exact budgets. -/
def FullFrozenBox (n p k X : ℕ) : Prop :=
  ∀ v q : ℕ, n ≤ v → 32*v ≤ 33*n → p ≤ q → 32*q ≤ 33*p → FullFrozenAt v q k X

private theorem restrict_vertices (fit : 32*v ≤ 33*n) (rows : Fin q → List (Fin v))
    (ss : ∀ i, (rows i).Nodup) (ok : BridgeFree (Before rows) k) :
    ∃ small : Fin q → List (Fin n), (∀ i, (small i).Nodup) ∧ BridgeFree (Before small) k ∧
      32*(∑ i, (rows i).length) ≤ 33*(∑ i, (small i).length) := by
  let S := pieceIncidences rows univ
  obtain ⟨A,_,size,keep⟩ := trim_weights_ratio (univ : Finset (Fin v))
    (projectionFiberCard S Prod.snd) (by decide : 32 ≤ 33) (by simpa using fit :
      32*(univ : Finset (Fin v)).card ≤ 33*n)
  let T := S.filter fun x => x.2 ∈ A
  have sub : T.image Prod.snd ⊆ A := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  obtain ⟨part,sp,fp,total⟩ := power_restrict_incidences (half := false) (k := k)
    rows ss ok T (filter_subset _ _)
  obtain ⟨out,nd,legal,mass⟩ := exists_disjoint_copies_with_budgets (t := 1)
    part sp fp (by rw [one_mul]; exact (card_le_card sub).trans size)
      (by simpa using card_le_univ (T.image Prod.fst) : 1*(T.image Prod.fst).card ≤ q)
    (N := n)
  refine ⟨out,nd,legal,?_⟩
  rw [mass,one_mul,total,← pieceIncidences_card ss univ]
  unfold projectionFiberCard at keep
  rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at keep
  simpa [S,T] using keep

private theorem box_amgm {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (le : z^6 ≤ u^5*v) : 6*z ≤ 5*u+v := by
  have bound := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num : (0:ℝ) ≤ 1/6) hu hv (by norm_num)
  have hz : z ≤ u^(5/6:ℝ)*v^(1/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hu,← Real.rpow_mul_natCast hv]
    norm_num
    exact le
  linarith

private theorem box_tangent {T a : ℕ} (le : 32^7*T^6*p ≤ 33^7*M^6*a) :
    150*T*p ≤ 70*M*p+575*M*a := by
  have upper : (25*T*p)^6 ≤ (14*M*p)^5*(575*M*a) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32^7 by positivity)
    calc
      _ = (25^6*p^5)*(32^7*T^6*p) := by ring
      _ ≤ (25^6*p^5)*(33^7*M^6*a) := Nat.mul_le_mul_left _ le
      _ = (25^6*33^7)*(p^5*M^6*a) := by ring
      _ ≤ (32^7*14^5*575)*(p^5*M^6*a) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have h : 6*(25*T*p) ≤ 5*(14*M*p)+575*M*a := by
    exact_mod_cast box_amgm (u := ↑(14*M*p)) (v := ↑(575*M*a)) (z := ↑(25*T*p))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast upper)
  linarith

private theorem box_gain (paths : Fin p → List (Fin n)) (hp : 0 < p)
    (mass : (∑ i, (paths i).length) = M) (dense : 40*p ≤ M)
    (loss : 7*M < 15*listLengthExcess paths (4*M/p)) :
    ∃ S : Finset (Fin p), 0 < S.card ∧ S.card < p ∧
      7*M < 15*(∑ i ∈ S, (paths i).length) ∧
      33^7*M^6*S.card < 32^7*(∑ i ∈ S, (paths i).length)^6*p := by
  let L := 4*M/p
  let S := univ.filter fun i => L < (paths i).length
  let T := ∑ i ∈ S, (paths i).length
  have eq : listLengthExcess paths L+S.card*L = T :=
    listLengthExcess_add_count_mul paths L
  change 7*M < 15*listLengthExcess paths L at loss
  have high : 7*M < 15*T := by omega
  have gain : 33^7*M^6*S.card < 32^7*T^6*p := by
    by_contra! bad
    have tangent := box_tangent bad
    have width : 575*M ≤ 150*L*p := by
      have floor : 4*M < (L+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self L)
      linarith
    rw [← eq] at tangent
    linarith [Nat.mul_le_mul_right S.card width,Nat.mul_lt_mul_of_pos_right loss hp,Nat.zero_le (M*p)]
  have small : T ≤ M := (sum_le_sum_of_subset (subset_univ S)).trans_eq mass
  have pos : 0 < S.card := by
    by_contra! h
    have zero : T = 0 := by simp [T,card_eq_zero.mp (show S.card = 0 by omega)]
    omega
  exact ⟨S,pos,lt_of_not_ge fun h => gain.not_ge
    (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left small _)) h),high,gain⟩

private theorem box_transfer {a T W : ℕ} (near : 32*q ≤ 33*p)
    (gain : 33^7*M^6*a < 32^7*T^6*q) (keep : 32*T ≤ 33*W) :
    M^6*a < W^6*p := by
  apply (mul_lt_mul_iff_right₀ (show 0 < (33:ℕ)^7 by positivity)).mp
  calc
    _ = 33^7*M^6*a := by ring
    _ < 32^7*T^6*q := gain
    _ = (32*T)^6*(32*q) := by ring
    _ ≤ (33*W)^6*(33*p) := Nat.mul_le_mul (Nat.pow_le_pow_left keep _) near
    _ = _ := by ring

private theorem box_shrink (near : 32*q ≤ 33*p) (upper : 32*v ≤ 33*n)
    (hp : 0 < q) (fit : q ≤ n) (paths : Fin q → List (Fin v))
    (ss : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) k)
    (mass : (∑ i, (paths i).length) = M) (dense : 40*n ≤ M)
    (loss : 7*M < 15*listLengthExcess paths (4*M/q)) :
    ∃ a < p, 0 < a ∧ ∃ rows : Fin a → List (Fin n), (∀ i, (rows i).Nodup) ∧
      BridgeFree (Before rows) k ∧ 8*(n+a) < ∑ i, (rows i).length ∧
      M^6*a < (∑ i, (rows i).length)^6*p := by
  obtain ⟨S,pos,fewer,heavy,gain⟩ := box_gain paths hp mass (by omega) loss
  let e := S.orderEmbOfFin rfl
  let part := paths ∘ e
  have sub : BridgeFree (Before part) k := by
    intro j size
    exact ⟨fun b => (free size).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
  have eq : (∑ i ∈ S, (paths i).length) = ∑ i, (part i).length := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  have small : (∑ i, (part i).length) ≤ M :=
    eq.symm.trans_le ((sum_le_sum_of_subset (subset_univ S)).trans_eq mass)
  rw [eq] at gain heavy
  have cut : S.card < p := by
    have h := box_transfer near gain (show 32*(∑ i, (part i).length) ≤ 33*M by omega)
    exact lt_of_not_ge fun le => h.not_ge (Nat.mul_le_mul_left _ le)
  obtain ⟨rows,simple,ok,keep⟩ := restrict_vertices upper part (fun i => ss _) sub
  exact ⟨S.card,cut,pos,rows,simple,ok,by omega,box_transfer near gain keep⟩

/-- A ceiling leaving room for a 33/32 increase in the path budget
admits simultaneous descent to a rectangle at the original averages. -/
theorem full_frozen_box_descent {Z : ℕ} (three : 3 ≤ k) (hp : 0 < p) (fit : 33*p ≤ 32*n)
    (large : 40*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length)
    (floor : 1024*n^2*X^9 ≤ Z) (score : Z*p^2 ≤ (∑ i, (seed i).length)^12) :
    ∃ q ≤ p, 0 < q ∧ FullFrozenBox n q k X ∧
      ∃ rows : Fin q → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
        Z*q^2 ≤ (∑ i, (rows i).length)^12 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨q,cap,pos,good,rows,ss,ok,high⟩ :=
      full_frozen_by_row_descent three hp (by omega) large seed simple legal rich floor score
    by_cases all : FullFrozenBox n q k X
    · exact ⟨q,cap,pos,all,rows,ss,ok,high⟩
    unfold FullFrozenBox at all
    push Not at all
    obtain ⟨v,t,hv,upper,ht,near,bad⟩ := all
    obtain ⟨base,_,valid,free,top,mass,_⟩ := good
    obtain ⟨out,nd,ad,eq⟩ := exists_disjoint_copies_with_budgets (half := false) (k := k) (t := 1)
      base (fun i => (valid i).2) free (by simpa using hv : 1*n ≤ v)
        (by simpa using ht : 1*q ≤ t)
    rw [one_mul] at eq
    have pt : 0 < t := by omega
    have pv : 0 < v := by omega
    obtain ⟨paths,dist,valid',ok',top',dense⟩ :=
      indexed_maximum_literal_of_le false (k := k) (by omega) pt (show t ≤ v by omega)
    let H := ∑ i, (paths i).length
    have compare : (∑ i, (base i).length) ≤ H := eq.symm.trans_le (top' out nd ad)
    have high' := high.trans (Nat.pow_le_pow_left ((top rows ss ok).trans compare) 12)
    have lower : X ≤ H := mass.trans compare
    have sp := fun i => (valid' i).2
    have loss : 7*H < 15*listLengthExcess paths (4*H/t) := by
      by_contra! small
      obtain ⟨u,hu,a,ha,clean,inj,ne,cleanSimple,legal',keep,under,caps⟩ :=
        regularization_list_frozen_distinct_of_indexed (half := false) (k := k) (retention := 104)
          paths dist (fun i => (valid' i).1) sp ok' (by omega) pv pt dense (by decide)
          (fun long => regularization_list_frozen_of_small_length_excess
            (half := false) (k := k) paths sp ok' (by simp) pv pt dense long small)
      exact bad ⟨paths,dist,valid',ok',top',lower,u,hu,a,ha,clean,inj,
        fun i => ⟨ne i,cleanSimple i⟩,legal',keep,under,caps⟩
    obtain ⟨a,fewer,pa,part,partSimple,partOK,rich',gain⟩ :=
      box_shrink near upper pt (by omega) paths sp (k := k) ok' rfl (large.trans lower) loss
    have next : Z*a^2 ≤ (∑ i, (part i).length)^12 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
      calc
        _ = (Z*q^2)*a^2 := by ring
        _ ≤ H^12*a^2 := Nat.mul_le_mul_right _ high'
        _ = (H^6*a)^2 := by ring
        _ ≤ _ := (Nat.pow_le_pow_left gain.le 2).trans_eq (by ring)
    exact (ih a (by omega) pa (by omega) part partSimple partOK rich' next).imp
      fun _ h => ⟨h.1.trans (by omega),h.2⟩

end OnlineReachabilityPreservers
