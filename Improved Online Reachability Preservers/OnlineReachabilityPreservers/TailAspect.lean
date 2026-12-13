import OnlineReachabilityPreservers.TailOutput
import OnlineReachabilityPreservers.ReturnAspect

/-! Use a single parameter for the distance to either known range of
budget ratios. At cutoff six the loss grows as the square root of its log. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M r : ℕ}

def Near (n p r : ℕ) := p^3 ≤ r^4*n^2 ∨ n^25 ≤ r^60*p^18

theorem fit_or_box (dense : n ≤ M) (pr : 0 < r) (near : Near n p r) :
    Fits n p M (r^2) ∨ LiftedPowerRange n p M := by
  rcases near with small|big
  · left
    left
    calc
      _ ≤ n^2*(r^4*n^2) := Nat.mul_le_mul_left _ small
      _ = r^4*n^4 := by ring
      _ ≤ r^6*M^4 := Nat.mul_le_mul (Nat.pow_le_pow_right pr (by decide)) (Nat.pow_le_pow_left dense _)
      _ = _ := by ring
  rcases le_total (n^3*p^2) (r^4*M^4) with large|low
  · left
    right
    exact large.trans_eq (by ring)
  exact Or.inr (Detour.Interior.box_of_ratio pr big low)

theorem aspect (rows : Family n p) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (low : 2 ≤ h) (high : h ≤ 4)
    (positive : 0 < mass rows) (pr : 0 < r) (near : Near n p r) :
    Clean n p (h+4) (mass rows) (cost h (r^2)) := by
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp (positive.trans_eq (pieceIncidences_card ss univ).symm)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : mass rows ≤ 8*max n p
  · exact linear hn hp positive (small.trans (Nat.mul_le_mul_right _ (by unfold threshold; omega)))
  rcases fit_or_box (show n ≤ mass rows by omega) pr near with fit|box
  · exact output rows ss free low high positive (by positivity) fit
  obtain ⟨v,hv,q,hq,out,_,valid,full,lo,hi,bounds⟩ :=
    exists_frozen_full_all_of_lifted_power_range hn hp (by omega) (by omega) box
  have raw : WideBudget.Clean true n p (h+4) (mass rows) :=
    ⟨v,hv,q,hq,out,fun j => (valid j).2,
      (show BridgeFree (Before out) (h+4) from fun j _ => full j).halfFree,by omega,hi,bounds⟩
  apply raise (raw.output positive)
  exact le_trans (show 294*25600 ≤ max 2 (2*flatCost h) by unfold flatCost; omega)
    ((Nat.le_mul_of_pos_right _ (RowBand.loss_pos (h+4) 1)).trans
      ((le_max_left ..).trans (le_max_right ..)))

theorem aspect_literal (rows : Family n p) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (low : 2 ≤ h) (high : h ≤ 4)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (pr : 0 < r) (near : Near n p r) :
    let M := mass rows
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q,
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      M ≤ (18*cost h (r^2))*mass out ∧ mass out ≤ M ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half:=true) (k:=h+4)
    rows distinct ne ss free (by omega) hn hp dense
    (fun _ => aspect rows ss free low high (hn.trans_le dense) pr near)

end OnlineReachabilityPreservers.Tail
