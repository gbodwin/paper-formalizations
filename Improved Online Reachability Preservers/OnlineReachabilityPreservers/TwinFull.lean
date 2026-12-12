import OnlineReachabilityPreservers.TwinScale
import OnlineReachabilityPreservers.TwinFullCount
import OnlineReachabilityPreservers.LedgerSplit
import OnlineReachabilityPreservers.LedgerTrim
import OnlineReachabilityPreservers.ForkClip

/-! Original-average cleaning in the dense full regime, with no assumptions
on intersections or on the placement or multiplicity of short returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Ledger
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

theorem regularization_list_frozen_full_dense_quadratic (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : 100*n*(h+5) ≤ ∑ i, (rows i).length)
    (long : 100*p ≤ ∑ i, (rows i).length)
    (volume : 100 * (23*h^2) * 200^4 * n^3 * p^3 ≤ (∑ i, (rows i).length)^5) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  let D := M/(100*n)
  let L := M/(100*p)
  let W := 4*M/p
  have tall : 100*n ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < h+5)).trans dense
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have room : 3*M ≤ p*W := by
    have t := Nat.lt_mul_div_succ (4*M) hp
    rw [Nat.mul_add,Nat.mul_one] at t
    unfold W
    omega
  obtain ⟨core,sub,mass,rich⟩ := Fork.clip ss (D+h+4)
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before core) (h+5) :=
    localOrderAdmissible_of_sublist (half := false) (k := h+5) ss sub free
  have upper : (∑ i, (core i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have small : 100*(far core h D L).card ≤ M :=
    full_charge hn hp tall long volume (full_far_count (by omega) nd ok rich L)
  obtain ⟨pieces,simple,legal,width,cap,keep⟩ :=
    Ledger.split nd ok large pos (upper.trans (by omega)) D L
  apply trim nd hn hp (by omega) (by omega) upper room pieces simple legal width (cap.trans upper)
  have a : 100*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
  have b : 100*(n*(D+h+5)) ≤ 2*M := by
    have one : 100*n*D ≤ M := Nat.mul_div_le ..
    rw [← mul_assoc,add_assoc D,mul_add]
    omega
  have c : n*(D+h+4) ≤ n*(D+h+5) := Nat.mul_le_mul_left _ (by omega)
  change 9*M ≤ 10*∑ j, (pieces j).length
  rw [show D+h+4+1 = D+h+5 by omega] at mass
  omega

theorem regularization_list_frozen_full_dense_quadratic_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : 100*n*(h+5) ≤ ∑ i, (rows i).length)
    (long : 100*p ≤ ∑ i, (rows i).length)
    (volume : 100 * (23*h^2) * 200^4 * n^3 * p^3 ≤ (∑ i, (rows i).length)^5) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := h+5)
    rows distinct ne ss free (by omega) hn hp
    (le_trans (by omega : n ≤ 100*n) ((Nat.le_mul_of_pos_right _ (by omega : 0 < h+5)).trans dense))
    (by decide) (fun _ => regularization_list_frozen_full_dense_quadratic rows ss large free hn hp dense long volume)

end OnlineReachabilityPreservers.Detour.Twin
