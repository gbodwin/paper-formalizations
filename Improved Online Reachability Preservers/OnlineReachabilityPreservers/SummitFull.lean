import OnlineReachabilityPreservers.SummitScale
import OnlineReachabilityPreservers.LedgerSplit
import OnlineReachabilityPreservers.LedgerTrim
import OnlineReachabilityPreservers.ForkClip

/-! At input averages linear in the cutoff, the fifth-power test
has an absolute coefficient.
It requires no intersection hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Ledger
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

theorem regularization_list_frozen_full_dense_uniform (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : 100*n*(2*h+5) ≤ ∑ i, (rows i).length)
    (long : 100*p*(2*h+1) ≤ ∑ i, (rows i).length)
    (volume : 100 * 3 * 200^4 * n^3 * p^3 ≤ (∑ i, (rows i).length)^5) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  let D := M/(100*n)
  let L := M/(100*p)
  let W := 4*M/p
  have high : 100*n*(h+5) ≤ M := (Nat.mul_le_mul_left _ (by omega : h+5 ≤ 2*h+5)).trans dense
  have tall : 100*n ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < h+5)).trans high
  have wide : 100*p ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*h+1)).trans long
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
    charge hn hp ((Nat.mul_le_mul_left _ (by omega : 2*h+1 ≤ 2*h+5)).trans dense) long volume (far_bound nd ok rich L)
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

theorem regularization_list_frozen_full_dense_uniform_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5))
    (hn : 0 < n) (hp : 0 < p) (dense : 100*n*(2*h+5) ≤ ∑ i, (rows i).length)
    (long : 100*p*(2*h+1) ≤ ∑ i, (rows i).length)
    (volume : 100 * 3 * 200^4 * n^3 * p^3 ≤ (∑ i, (rows i).length)^5) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := h+5)
    rows distinct ne ss free (by omega) hn hp
    (le_trans (by omega : n ≤ 100*n) ((Nat.le_mul_of_pos_right _ (by omega : 0 < 2*h+5)).trans dense))
    (by decide) (fun _ => regularization_list_frozen_full_dense_uniform rows ss large free hn hp dense long volume)

end OnlineReachabilityPreservers.Detour.Summit
