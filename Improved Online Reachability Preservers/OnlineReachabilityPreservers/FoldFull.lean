import OnlineReachabilityPreservers.FoldTrim
import OnlineReachabilityPreservers.CascadeFull

/-! The one-reserve cleaning loss grows at most quartically in k.
This compares to the full input and uses the output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ}

def factor (k : ℕ) :=
  if k ≤ 14 then fullFixedCutoffLoss k else 64*loss ((k-12)/2)

theorem indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (positive : 0 < ∑ i, (rows i).length) :
    Cascade.Output n p k (∑ i, (rows i).length) (factor k) := by
  unfold factor
  split
  · exact regularization_list_output_average_full_fixed_cutoff rows ss free positive
  let M := ∑ i, (rows i).length
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  let r := (k-12)/2
  have lo : 2*r+12 ≤ k := by unfold r; omega
  have hi : k ≤ 2*r+13 := by unfold r; omega
  by_cases low : M ≤ 64*max n p
  · have c : 0 < cost r := cost_pos _
    have factor : 0 < loss r := by unfold loss; positivity
    exact (Cascade.linear (k := k) hn hp positive (by decide) low).weaken
      (Nat.le_mul_of_pos_right _ factor)
  obtain ⟨kept,sub,mass,cycle⟩ := Detour.eliminate_cycles rows ss (by decide : 0 < 2)
    (fun _ le => free (by omega))
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := kept) (half := false) ss sub free
  have one := cycle.unique (by decide) (fun _ le => ok (by omega))
  have lower : M ≤ 64*∑ i, (kept i).length := mass
  have room : max n p ≤ ∑ i, (kept i).length := by omega
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  exact (trim kept nd ⟨one,cycle,ok,by omega⟩ lo hi hn hp
    ((le_max_left ..).trans room) ((le_max_right ..).trans room)).lift upper lower

theorem literal (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (feasible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) k) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → BridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v), Function.Injective clean ∧
        (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
        (∑ i, (rows i).length) ≤ (18*factor k)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ ∑ i, (rows i).length ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) false hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := k)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by omega) hn hp dense
      (fun _ => indexed
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

theorem quartic (k : ℕ) : factor k ≤ 2^36 * (k+1)^4 := by
  unfold factor
  split
  · rename_i _small
    have low : 0 < (k+1)^4 := by positivity
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ low)
    unfold fullFixedCutoffLoss
    split
    · decide
    decide
  let r := (k-12)/2
  have bound : cost r ≤ 4*(k+1)^2 := by
    unfold cost
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by unfold r; omega)) (by unfold r; omega)
  have cap : max (128*cost r) (1152*523) ≤ 602496*(k+1)^2 := by
    apply max_le
    · exact (Nat.mul_le_mul_left 128 bound).trans (by rw [← mul_assoc]; gcongr; decide)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  refine (Nat.mul_le_mul_left 64 (Nat.mul_le_mul bound cap)).trans ?_
  rw [show 64*(4*(k+1)^2*(602496*(k+1)^2)) = 154238976*(k+1)^4 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

end OnlineReachabilityPreservers.Fold
