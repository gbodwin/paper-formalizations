import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import OnlineReachabilityPreservers.DiagonalBands
import OnlineReachabilityPreservers.FrozenLengthCappedPaths
import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.HalfThreeUpstreamMass

/-! Original averages at prescribed vertex budgets under full exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k X M : ℕ}

private theorem sixth_amgm {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (le : z^6 ≤ u^5*v) : 6*z ≤ 5*u+v := by
  have bound := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num : (0:ℝ) ≤ 1/6) hu hv (by norm_num)
  have hz : z ≤ u^(5/6:ℝ)*v^(1/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hu,← Real.rpow_mul_natCast hv]
    norm_num
    exact le
  linarith

private theorem sixth_tangent {T a : ℕ} (le : T^6*p ≤ M^6*a) :
    120*T*p ≤ 55*M*p+400*M*a := by
  have upper : (20*T*p)^6 ≤ (11*M*p)^5*(400*M*a) := calc
    _ = (20^6*p^5)*(T^6*p) := by ring
    _ ≤ (20^6*p^5)*(M^6*a) := Nat.mul_le_mul_left _ le
    _ ≤ ((11^5*400)*p^5)*(M^6*a) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by ring
  have h : 6*(20*T*p) ≤ 5*(11*M*p)+400*M*a := by
    exact_mod_cast sixth_amgm (u := ↑(11*M*p)) (v := ↑(400*M*a)) (z := ↑(20*T*p))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast upper)
  linarith

/-- When clipping costs more than seven fifteenths, the overlong
rows alone strictly increase the sixth power of mass per row. -/
theorem sixth_gain_of_length_excess (paths : Fin p → List (Fin n)) (hp : 0 < p)
    (mass : (∑ i, (paths i).length) = M) (dense : 40*p ≤ M)
    (loss : 7*M < 15*listLengthExcess paths (4*M/p)) :
    ∃ S : Finset (Fin p), 0 < S.card ∧ S.card < p ∧
      7*M < 15*(∑ i ∈ S, (paths i).length) ∧
      M^6*S.card < (∑ i ∈ S, (paths i).length)^6*p := by
  let L := 4*M/p
  let S := univ.filter fun i => L < (paths i).length
  let T := ∑ i ∈ S, (paths i).length
  have eq : listLengthExcess paths L+S.card*L = T :=
    listLengthExcess_add_count_mul paths L
  change 7*M < 15*listLengthExcess paths L at loss
  have high : 7*M < 15*T := by omega
  have gain : M^6*S.card < T^6*p := by
    by_contra! bad
    have tangent := sixth_tangent bad
    have width : 400*M ≤ 120*L*p := by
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
    (Nat.mul_le_mul (Nat.pow_le_pow_left small _) h),high,gain⟩

/-- A path count with a literal maximum admitting the original four
caps. The vertex budget is fixed and the mass is at least X. -/
def FullFrozenAt (n p k X : ℕ) : Prop :=
  ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
    (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (Before paths) k ∧
    (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      BridgeFree (Before other) k → (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
    let H := ∑ i, (paths i).length
    X ≤ H ∧ ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) k ∧ H ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ H ∧ frozenListCaps n p H clean

/-- Descend only in the row budget. The half-three cubic estimate
keeps the mass at least X at each stage. -/
theorem full_frozen_by_row_descent {Z : ℕ} (three : 3 ≤ k) (hp : 0 < p) (fit : p ≤ n)
    (large : 40*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length)
    (floor : 1024*n^2*X^9 ≤ Z) (score : Z*p^2 ≤ (∑ i, (seed i).length)^12) :
    ∃ q ≤ p, 0 < q ∧ FullFrozenAt n q k X ∧
      ∃ rows : Fin q → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
        Z*q^2 ≤ (∑ i, (rows i).length)^12 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hn := hp.trans_le fit
    obtain ⟨paths,dist,valid,ok,top,dense⟩ :=
      indexed_maximum_literal_of_le false (k := k) (by omega) hp fit
    let H := ∑ i, (paths i).length
    have ss := fun i => (valid i).2
    have free : BridgeFree (Before paths) k := ok
    have compare : (∑ i, (seed i).length) ≤ H := top seed simple legal
    have current := score.trans (Nat.pow_le_pow_left compare 12)
    have cube : H^3 ≤ 1024*(n*p)^2 :=
      (half_three_mass_cubic_or_linear paths ss free.halfFree three).resolve_left
        (rich.trans_le compare).not_ge
    have mass : X ≤ H := by
      apply (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 1024*(n*p)^2 by positivity)
      calc
        _ = 1024*n^2*X^9*p^2 := by ring
        _ ≤ H^12 := (Nat.mul_le_mul_right _ floor).trans current
        _ = H^3*H^9 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ cube
    by_cases small : 15*listLengthExcess paths (4*H/p) ≤ 7*H
    · obtain ⟨v,hv,q,hq,out,inj,ne,nd,ad,keep,under,caps⟩ :=
        regularization_list_frozen_distinct_of_indexed (half := false) (k := k) (retention := 104)
          paths dist (fun i => (valid i).1) ss ok (by omega) hn hp dense (by decide)
          (fun long => regularization_list_frozen_of_small_length_excess
            (half := false) (k := k) paths ss ok (by simp) hn hp dense long small)
      exact ⟨p,le_rfl,hp,⟨paths,dist,valid,free,top,mass,v,hv,q,hq,out,inj,
        fun i => ⟨ne i,nd i⟩,ad,keep,under,caps⟩,paths,ss,free,current⟩
    obtain ⟨S,pos,fewer,heavy,gain⟩ := sixth_gain_of_length_excess paths hp
      (show (∑ i, (paths i).length) = H from rfl) (by omega) (lt_of_not_ge small)
    let e := S.orderEmbOfFin rfl
    let rows := paths ∘ e
    have sub : BridgeFree (Before rows) k := by
      intro j size
      exact ⟨fun b => (free size).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
    have eq : (∑ i ∈ S, (paths i).length) = ∑ i, (rows i).length := by
      conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
      rfl
    rw [eq] at gain heavy
    refine ih S.card fewer pos (fewer.le.trans fit) rows (fun i => ss _) sub (by omega) ?_ |>.imp ?_
    · apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
      calc
        _ = (Z*p^2)*S.card^2 := by ring
        _ ≤ H^12*S.card^2 := Nat.mul_le_mul_right _ current
        _ = (H^6*S.card)^2 := by ring
        _ ≤ _ := (Nat.pow_le_pow_left gain.le 2).trans_eq (by ring)
    · exact fun _ h => ⟨h.1.trans fewer.le,h.2⟩

theorem fixed_vertex_seed {r : ℕ} (hp : 0 < p) (fit : p ≤ n)
    (hr : 40 ≤ r) (big : 2^46*n^3*r^9 ≤ p^4) (k : ℕ) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      8*(n+p) < ∑ i, (rows i).length ∧
      (n^4*p^3)^2 ≤ 8^12*(∑ i, (rows i).length)^12 := by
  have hn := hp.trans_le fit
  have high : 2^46*n^2 ≤ p^3 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ ≤ 2^46*n^2*n := Nat.mul_le_mul_left _ fit
      _ = 2^46*n^3 := by ring
      _ ≤ 2^46*n^3*r^9 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      _ ≤ p^4 := big
      _ = _ := by ring
  let t := Nat.nthRoot 6 (n^4*p^3)
  have low : 65*n ≤ t := by
    apply (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr
    calc
      _ = n^4*(65^6*n^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by decide : 65^6 ≤ 2^46)).trans high)
  have lower : n^4*p^3 ≤ (2*t)^6 :=
    (Nat.lt_pow_nthRoot_add_one (by decide : 6 ≠ 0) (n^4*p^3)).le.trans
      (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) _)
  have upper : (2*t)^6 ≤ 512*(n*p)^3*max n p := by
    rw [max_eq_left fit,mul_pow]
    calc
      _ ≤ 512*(n^4*p^3) := Nat.mul_le_mul (by decide)
        ((Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mp le_rfl)
      _ = _ := by ring
  obtain ⟨a,ha,b,hb,base,_,valid,free,mass,_,_⟩ :=
    exists_frozen_full_all_of_symmetric_density hn hp (by omega : 8*n ≤ 2*t) (by omega) upper
  obtain ⟨rows,ss,ok,total⟩ := exists_disjoint_copies_with_budgets (t := 1) (k := k) (half := false)
    base (fun i => (valid i).2) (fun j _ => free j)
    (by simpa using ha : 1*a ≤ n) (by simpa using hb : 1*b ≤ p)
  rw [one_mul] at total
  rw [← total] at mass
  refine ⟨rows,ss,ok,by omega,?_⟩
  calc
    (n^4*p^3)^2 ≤ ((2*t)^6)^2 := Nat.pow_le_pow_left lower _
    _ = (2*t)^12 := by ring
    _ ≤ _ := (Nat.pow_le_pow_left mass 12).trans_eq (by ring)

/-- Prescribe the vertex count and a ceiling on the row count.
Both original averages are at least r at the selected exact pair. -/
theorem full_frozen_fixed_vertex {r : ℕ} (three : 3 ≤ k)
    (hp : 0 < p) (fit : p ≤ n) (hr : 40 ≤ r) (big : 2^46*n^3*r^9 ≤ p^4) :
    ∃ q ≤ p, 0 < q ∧ FullFrozenAt n q k (r*n) := by
  obtain ⟨rows,ss,ok,rich,score⟩ := fixed_vertex_seed hp fit hr big k
  obtain ⟨q,hq,pos,witness,_⟩ := full_frozen_by_row_descent three hp fit
    (Nat.mul_le_mul_right _ hr) rows ss ok rich le_rfl (by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^12 by positivity)
      calc
        _ = (n^8*p^2)*(2^46*n^3*r^9) := by ring
        _ ≤ (n^8*p^2)*p^4 := Nat.mul_le_mul_left _ big
        _ = (n^4*p^3)^2 := by ring
        _ ≤ _ := score)
  exact ⟨q,hq,pos,witness⟩

/-- Every sufficiently large n occurs, for every fixed full cutoff
at least three. The selected path count may depend on the cutoff. -/
theorem full_frozen_every_large_vertex {r : ℕ} (three : 3 ≤ k)
    (hr : 40 ≤ r) (big : 2^46*r^9 ≤ n) :
    ∃ q ≤ n, 0 < q ∧ FullFrozenAt n q k (r*n) := by
  have pos : 0 < r := by omega
  apply full_frozen_fixed_vertex three ((show 0 < 2^46*r^9 by positivity).trans_le big) le_rfl hr
  calc
    _ = n^3*(2^46*r^9) := by ring
    _ ≤ n^3*n := Nat.mul_le_mul_left _ big
    _ = _ := by ring

end OnlineReachabilityPreservers
