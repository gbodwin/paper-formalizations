import OnlineReachabilityPreservers.CascadeLattice
import OnlineReachabilityPreservers.CascadeVolume
import OnlineReachabilityPreservers.CascadeSplit

/-! The two cases at a fixed cutoff. Switch to the lattice only if
a short crossing survives both selections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset MixedBlock OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p k r : ℕ}

def cost (r : ℕ) := 4*(2*(r+1)+7)*(2*(r+1)+9)*(8*(r+3))

def loss (r : ℕ) := 128*cost r*cost r

theorem cost_min (r : ℕ) : 9504 ≤ cost r := by
  unfold cost
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 4 (show 9 ≤ 2*(r+1)+7 by omega))
    (show 11 ≤ 2*(r+1)+9 by omega)) (show 24 ≤ 8*(r+3) by omega)

set_option maxHeartbeats 500000 in
theorem trim (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (h : Base rows k) (lo : 2*r+12 ≤ k) (hi : k ≤ 2*r+13)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    Output n p k (∑ i, (rows i).length) (loss r) := by
  classical
  let M := ∑ i, (rows i).length
  let W := M/p
  have pos : 0 < W := Nat.div_pos long hp
  obtain ⟨U,sub,mass,supply⟩ := Span.select rows ss W (r+1)
  obtain ⟨T,incl,credit,both⟩ := Span.reserve (g := r) supply
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ ((incl i).trans (sub i)) W
  have upper : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans_eq (splitListPaths_size rows ss W)
  have share : M ≤ cost r * ∑ j, (pieces j).length := by
    unfold cost
    rw [total,mul_assoc _ (8*(r+3))]
    exact mass.trans (Nat.mul_le_mul_left _ credit)
  have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
  change Fintype.card (ListBlockIndex rows W) ≤ p + M/W at bound
  have low := cost_min r
  have posC : 0 < cost r := by omega
  by_cases trigger : ∃ P x, x ∈ T P ∧ ActiveCross rows W T P x (r+3)
  · have slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p := by
      have twice : M/W ≤ 2*p := by
        apply Nat.le_of_mul_le_mul_right _ pos
        have a : M < p*(W+1) := Nat.lt_mul_div_succ M hp
        have b := Nat.le_mul_of_pos_right p pos
        rw [mul_add,mul_one] at a
        rw [mul_assoc]
        exact (Nat.div_mul_le_self M W).trans (by omega)
      omega
    have positive : 0 < ∑ j, (pieces j).length := by
      have : 0 < M := hn.trans_le dense
      exact Nat.pos_of_mul_pos_left (this.trans_le share)
    have out := lattice (k := k) hn hp positive (volume ss h lo hn hp slots both trigger)
    apply (out.lift upper share).weaken
    unfold loss
    rw [mul_comm (128*cost r) (cost r)]
    exact Nat.mul_le_mul_left _ (by omega)
  have slots : Fintype.card (ListBlockIndex rows W)*W ≤ 2*M := by
    refine (Nat.mul_le_mul_right W bound).trans ?_
    rw [Nat.add_mul]
    have a : p*W ≤ M := Nat.mul_div_le M p
    have b := Nat.div_mul_le_self M W
    omega
  have legal := Cascade.split ss (show Quiet rows W k r T from ⟨h,hi,trigger⟩) both.supply
  rw [show loss r = 16*(cost r*(4*(2*cost r))) by unfold loss; ring]
  exact full_capacity_trim (r := cost r) (b := 2*cost r) (W := W) (M := M) (cutoff := k) pieces simple legal hn hp dense long le_rfl
    (Nat.mul_pos (by decide) posC)
    (slots.trans ((Nat.mul_le_mul_left 2 share).trans_eq (mul_assoc 2 (cost r) _).symm))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _)) share upper

end OnlineReachabilityPreservers.Cascade
