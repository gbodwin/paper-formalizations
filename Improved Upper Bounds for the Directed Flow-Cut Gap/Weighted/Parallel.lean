import Weighted.Pull
namespace Directed.Weighted
open Finset
variable {V K : Type} [Fintype V] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G] {c w : V → K}

theorem dup_spec (C : ℕ) (cap : Cap N A) (hn : 1 ≤ n) (low : n ≤ Fintype.card V)
    (up : budget (Fintype.card V) ≤ N) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hcw : ∑ x, w x ≤ (Fintype.card V : K)) (hb : 0 < bill c w)
    (hW : 0 < ∑ x, w x) (hs : 1 ≤ s) (hi : 8*∑ x, w x ≤ s^2) :
    Good C n N (dup G c w C) (Cuts G w)
      (fun X => ∑ x ∈ X, c x ≤ bill c w * (4*(2*(A*s)))) := by
  let W := ∑ x, w x
  let B := bill c w
  let L := univ.filter (fun x => 2 * B < c x)
  let m := copies c B W
  have hu : ∀ x, 0 ≤ boosted w L x := by
    intro x
    unfold boosted
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hw x)
  let _ := copyOrder m
  let _ := dupDec G L m
  have size := copy_count hc hb hW.le hcw
  have hh := copy_mass hc hw hb L
  let p := unit_spec (parallel (close G L) m) C cap hn
    (low.trans (copy_lower m (fun _ => Nat.succ_pos _)))
    ((Nat.mul_le_mul_left 2 size).trans up) (fun x => hu x.1) hs
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:K) ≤ 2)).trans (by linarith))
  unfold dup
  apply Good.map (f:=fun Y => decode m Y \ L) p
  · intro Y hy
    exact pull_close (discard_expensive hc hw hb) (decode_spec _ (fun _ => Nat.succ_pos _) hu hy).1
  intro Y hy hcost
  let X := decode m Y
  have hsize := (decode_spec _ (fun _ => Nat.succ_pos _) hu hy).2
  have sp : 0<s := by linarith
  have ha : 0 ≤ 2*((A:K)*s) := by positivity
  apply le_of_mul_le_mul_right _ hW
  calc
    _ = ∑ x ∈ X \ L, c x * W := sum_mul _ _ _
    _ ≤ ∑ x ∈ X \ L, (m x : K) * B := by
      apply sum_le_sum
      intro x hx'
      have e : c x ≤ 2 * B := le_of_not_gt fun h =>
        (mem_sdiff.mp hx').2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      apply (div_le_iff₀ hb).mp
      simp only [m, copies, min_eq_left e, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    _ ≤ ∑ x ∈ X, (m x : K) * B := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) hb.le)
    _ = (↑(∑ x ∈ X, m x) : K) * B := by rw [Nat.cast_sum, sum_mul]
    _ ≤ (Y.card : K) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) hb.le
    _ ≤ (4*W*(2*(A*s))) * B := mul_le_mul_of_nonneg_right
        (hcost.trans (mul_le_mul_of_nonneg_right (copy_mass hc hw hb L) ha)) hb.le
    _ = _ := by change 4*W*(2*(A*s))*B = B*(4*(2*(A*s)))*W; ring

end Directed.Weighted
