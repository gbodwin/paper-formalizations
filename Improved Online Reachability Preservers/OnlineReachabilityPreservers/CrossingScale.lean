import OnlineReachabilityPreservers.CrossingSplit
import OnlineReachabilityPreservers.LiftedBoxRows

/-! Compare the seventh-power count with the lattice construction
at the unmodified input mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M r k K : ℕ} {src : Fin p → List (Fin n)}

def scale (r : ℕ) := 20 * (factor r * 96)

theorem scale_eq (r : ℕ) : scale r = 491520*r := by unfold scale factor; ring

theorem overlap (large : 0 < M)
    (room : K^7 * min n p ≤ 512*M ∨ K^42 * (n*p)^3 ≤ (512 * max n p)^7)
    (small : M^7 ≤ K^7 * (n*p)^4) : M^6 ≤ 512*(n*p)^3*max n p := by
  rcases room with high | far
  · apply Nat.le_of_mul_le_mul_right _ large
    calc
      M^6*M = M^7 := by ring
      _ ≤ _ := small
      _ = K^7 * (min n p * max n p) * (n*p)^3 := by rw [min_mul_max]; ring
      _ = K^7 * min n p * (max n p * (n*p)^3) := by ring
      _ ≤ 512*M * (max n p * (n*p)^3) := Nat.mul_le_mul_right _ high
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  calc
    (M^6)^7 = (M^7)^6 := by ring
    _ ≤ (K^7 * (n*p)^4)^6 := Nat.pow_le_pow_left small _
    _ = K^42 * (n*p)^3 * ((n*p)^3)^7 := by ring
    _ ≤ (512 * max n p)^7 * ((n*p)^3)^7 := Nat.mul_le_mul_right _ far
    _ = _ := by ring

theorem ample (enough : K^42 ≤ max n p) : K^42 * (n*p)^3 ≤ (512 * max n p)^7 := by
  have le : n*p ≤ max n p * max n p := Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
  refine (Nat.mul_le_mul enough (Nat.pow_le_pow_left le 3)).trans ?_
  rw [show max n p * (max n p * max n p)^3 = (max n p)^7 by ring]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _

theorem slots (ss : ∀ i, (src i).Nodup) (hp : 0 < p)
    (long : p ≤ ∑ i, (src i).length) :
    let M := ∑ i, (src i).length
    Fintype.card (ListBlockIndex src (4*M/p)) ≤ 3*p := by
  intro M
  change p ≤ M at long
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have bound := blockIndex_card_precise (fun i => (src i).toFinset) pos
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
  have fit : M ≤ p*W := by
    have a := Nat.lt_mul_div_succ (4*M) hp
    rw [mul_add,mul_one] at a
    unfold W
    omega
  have card : M/W ≤ p := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self M W).trans fit) pos
  exact bound.trans (show p + M/W ≤ 3*p by omega)

theorem heavy (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) k)
    (hn : 0 < n) (hp : 0 < p) (budget : 2*r+7 ≤ k) (pos : 0 < r)
    (long : p ≤ ∑ i, (src i).length)
    (dense : scale r * max n p ≤ ∑ i, (src i).length)
    (many : let M := ∑ i, (src i).length
            M ≤ 20 * cost src (4*M/p) r) :
    let M := ∑ i, (src i).length
    M^7 ≤ (scale r)^7 * (n*p)^4 := by
  intro M
  let B := cost src (4*M/p) r
  change M ≤ 20*B at many
  have high : factor r * 96 * max n p ≤ B := by
    unfold scale at dense
    rw [mul_assoc] at dense
    exact Nat.le_of_mul_le_mul_left (dense.trans many) (by decide)
  have small : B^7 ≤ (factor r * 96)^7 * (n*p)^4 :=
    count ss free budget pos hn hp (slots ss hp long) high
  unfold scale
  refine (Nat.pow_le_pow_left many 7).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ small

end OnlineReachabilityPreservers.Crossing
