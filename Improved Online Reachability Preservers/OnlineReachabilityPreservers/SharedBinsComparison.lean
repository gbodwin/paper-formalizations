import OnlineReachabilityPreservers.SharedBinsConcentration
import OnlineReachabilityPreservers.FrozenSmallBudgets

/-! Comparison with grouping the entire occupied support by size.
For high mass the older sufficient inequalities cannot hold together,
even after removing empty labels. This concerns one test, not the
existence of a cleaning or the performance of every partition. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {n p k M v t q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

theorem support_moment (ss : ∀ i, (rows i).Nodup)
    (legal : localOrderAdmissible half k rows) (two : 2 ≤ k) :
    let v := (activeListVertices rows).card
    let t := (activeListIndices rows).card
    mass rows ^ 2 ≤ t*(2*(v*v-v)+mass rows) := by
  obtain ⟨simple,ok,total,_,_⟩ := relabelListPathsFin_spec (activeListPaths rows)
    (activeListPaths_simple rows ss) (activeListPaths_admissible rows ss legal)
  have free : HalfBridgeFree (SourceAudit.BeforeIn (relabelListPathsFin (activeListPaths rows))) k := by
    cases half
    · exact BridgeFree.halfFree ok
    exact ok
  have h := listMass_square_le_halfTwo _ simple free two
  simpa only [total,activeListPaths_mass rows ss,Fintype.card_coe,mass] using h

theorem obstruction (hp : 0 < p) (lo : 12*max v t < M)
    (pairs : M^2 ≤ t*(2*(v*v-v)+M)) (fit : v ≤ q*(4*M/p)) (room : 3*(t*q) ≤ 4*p) :
    False := by
  have small : 3*(v*t) ≤ 16*M := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ ≤ 3*(q*(4*M/p)*t)*p := by gcongr
      _ = 3*(t*q)*((4*M/p)*p) := by ring
      _ ≤ 4*p*(4*M) := Nat.mul_le_mul room (Nat.div_mul_le_self ..)
      _ = _ := by ring
  have up := pairs.trans (Nat.mul_le_mul_left t
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.sub_le (v*v) v)) M))
  have pos : 0 < M := by omega
  have low := Nat.mul_lt_mul_of_pos_right (show 32*v+3*t < 3*M by omega) pos
  nlinarith only [up,low,Nat.mul_le_mul_right (2*v) small]

theorem no_capacity_groups (ss : ∀ i, (rows i).Nodup)
    (legal : localOrderAdmissible half k rows) (two : 2 ≤ k) (hp : 0 < p)
    (high : 12*max n p < mass rows)
    (fit : (activeListVertices rows).card ≤ q*(4*mass rows/p))
    (room : 3*((activeListIndices rows).card*q) ≤ 4*p) : False := by
  have a : (activeListVertices rows).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have b : (activeListIndices rows).card ≤ p := (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact obstruction hp (by omega) (support_moment ss legal two) fit room

end OnlineReachabilityPreservers.SharedBins
