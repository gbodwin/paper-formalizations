import OnlineReachabilityPreservers.BeaconLoss
import OnlineReachabilityPreservers.DetourHalfFrozen

/-! At the cubic scale the count can pay for every return, including
adjacent comparisons. This also protects the vertex split. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem cubic {B : ℕ} (hn : 0 < n) (hp : 0 < p)
    (dense : 20*n ≤ M) (long : 20*p ≤ M)
    (volume : 40 * (4*h)^4 * 40^2 * n^3 * p ≤ M^3)
    (counted : B * 1 * (M/(20*n)) * (M/(20*p)) ≤ 2*(4*h)^4*(n*n)) :
    20*B ≤ M := by
  let D := M/(20*n)
  let L := M/(20*p)
  have d : M ≤ 2*(20*n)*D := Fork.twice (by omega) dense
  have l : M ≤ 2*(20*p)*L := Fork.twice (by omega) long
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M*M by positivity)
  calc
    _ ≤ 20*B*((2*(20*n)*D)*(2*(20*p)*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul d l)
    _ = 20*40^2*n*p*(B*1*D*L) := by ring
    _ ≤ 20*40^2*n*p*(2*(4*h)^4*(n*n)) := Nat.mul_le_mul_left _ counted
    _ = 40 * (4*h)^4 * 40^2 * n^3 * p := by ring
    _ ≤ M^3 := volume
    _ = _ := by ring

theorem purge (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 20*n*(h+1) ≤ ∑ i, (rows i).length)
    (long : 20*p*h ≤ ∑ i, (rows i).length)
    (volume : 40 * (4*h)^4 * 40^2 * n^3 * p ≤ (∑ i, (rows i).length)^3) :
    ∃ kept, (∀ i, List.Sublist (kept i) (rows i)) ∧
      7*(∑ i, (rows i).length) ≤ 10*(∑ i, (kept i).length) ∧ NoCycle kept h := by
  let M := ∑ i, (rows i).length
  let D := M/(20*n)
  let L := M/(20*p)
  have tall : 20*n ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < h+1)).trans dense
  have wide : 20*p ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < h)).trans long
  have small : 20*(far rows h D L 1).card ≤ M :=
    cubic (h := h) hn hp tall wide volume (by simpa only [Fintype.card_fin] using Beacon.count ss large free D L 1)
  obtain ⟨E,cost,near⟩ := loss rows h D L 1
  rw [Fintype.card_fin] at cost
  let kept := erasePieceIncidences rows E
  have sub := erasePieceIncidences_sublist rows E
  refine ⟨kept,sub,?_,?_⟩
  · have paid : M ≤ (∑ i, (kept i).length) + E.card :=
      (erasePieceIncidences_mass_add_loss ss univ E).symm.trans_le
        (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
    have a : 20*(p*L) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
    have b : 20*(n*D) ≤ M := by rw [← mul_assoc]; exact Nat.mul_div_le ..
    rw [show p*(L+h) = p*L+p*h by ring,show n*(D+h+1) = n*D+n*(h+1) by ring] at cost
    rw [mul_assoc] at dense long
    omega
  intro i x y a step ret nd off len
  have orig := listBefore_of_sublist (ss i) (sub i) step
  have gap := near i x y a (mem_erasePieceIncidences.mp step.2.1).2 orig (ret.lift ss sub) nd off len
  exact (Nat.not_lt_of_ge orig.2.2) gap

end OnlineReachabilityPreservers.Detour.Beacon
