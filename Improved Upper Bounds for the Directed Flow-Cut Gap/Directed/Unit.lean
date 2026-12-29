import Directed.Parallel
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Repair to v3, §3.2. Keep the endpoints. Shortcut expensive internal vertices
and cap multiplicities. A pointwise finite bound, using upper envelopes. -/
namespace Directed
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def UnitBound (n : ℕ) (W A : K) : Prop :=
  ∀ (U : Type) [Fintype U] (H : U → U → Prop) (u : U → K),
    Fintype.card U ≤ n → (∀ x, 0 ≤ u x) → (∑ x, u x) ≤ W →
    ∃ Y : Finset U, Cuts H u Y ∧ (Y.card : K) ≤ (∑ x, u x) * A

variable {V : Type} [Fintype V] {w c : V → K} {W B A : K}

theorem discard_expensive (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hb : 0 < bill c w) :
    ∑ x ∈ univ.filter (fun x => 2 * bill c w < c x), w x ≤ 1 / 2 := by
  let L := univ.filter (fun x => 2 * bill c w < c x)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * bill c w by positivity)
  calc
    _ = ∑ x ∈ L, 2 * bill c w * w x := mul_sum _ _ _
    _ ≤ ∑ x ∈ L, c x * w x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (mem_filter.mp hx).2.le (hw x)
    _ ≤ bill c w := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => mul_nonneg (hc x) (hw x))
    _ = _ := by ring

variable [FloorSemiring K]

def copies (c : V → K) (B W : K) (x : V) := ⌊min (c x) (2*B) * W / B⌋₊ + 1

omit [Fintype V] in
theorem copy_upper (hc : ∀ x, 0 ≤ c x) (hb : 0 < B) (hw : 0 ≤ W) (x : V) :
    (copies c B W x : K) ≤ min (c x) (2*B) * W / B + 1 := by
  have h : 0 ≤ min (c x) (2 * B) := le_min (hc x) (by positivity)
  simp only [copies, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (div_nonneg (mul_nonneg h hw) hb.le)) _

theorem copy_count (hc : ∀ x, 0 ≤ c x) (hb : 0 < B) (hw : 0 ≤ W)
    (hn : W ≤ (Fintype.card V : K)) :
    Fintype.card (Copies (copies c B W)) ≤ Fintype.card V * (2 * Fintype.card V + 1) := by
  rw [copies_size]
  have h : ∀ x, copies c B W x ≤ 2 * Fintype.card V + 1 := by
    intro x
    apply (Nat.cast_le (α := K)).mp
    push_cast
    refine (copy_upper hc hb hw x).trans ?_
    gcongr
    rw [div_le_iff₀ hb]
    calc
      _ ≤ (2*B) * (Fintype.card V : K) :=
        mul_le_mul (min_le_right _ _) hn hw (by positivity)
      _ = _ := by ring
  exact (sum_le_sum (s := univ) fun x _ => h x).trans (by simp)

theorem copy_mass [DecidableEq V] (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hb : 0 < bill c w) (L : Finset V) :
    ∑ y : Copies (copies c (bill c w) (∑ x, w x)), boosted w L y.1 ≤ 4 * ∑ x, w x := by
  let W := ∑ x, w x
  let B := bill c w
  have hw' : 0 ≤ W := sum_nonneg (fun x _ => hw x)
  rw [copies_total]
  calc
    _ ≤ ∑ x, ((c x * w x) * (2*W/B) + 2 * w x) := by
      apply sum_le_sum
      intro x _
      have hu : (copies c B W x : K) ≤ c x * W / B + 1 := by
        refine (copy_upper hc hb hw' x).trans ?_
        exact add_le_add_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hw') hb.le) _
      have h1 : boosted w L x ≤ 2 * w x := by
        unfold boosted
        split
        · exact mul_nonneg (by norm_num) (hw x)
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (copies c B W x))).trans
        ((mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num) (hw x))).trans (by
          apply le_of_eq
          ring))
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      change B * (2*W/B) + 2*W = 4 * W
      rw [mul_div_cancel₀ _ (show B ≠ 0 from hb.ne')]
      ring

theorem reduce_positive (G : V → V → Prop) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hn : ∑ x, w x ≤ (Fintype.card V : K)) (hb : 0 < bill c w)
    (hW : 0 < ∑ x, w x) (ha : 0 ≤ A)
    (solve : UnitBound (Fintype.card V * (2 * Fintype.card V + 1)) (4 * ∑ x, w x) A) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, c x ≤ bill c w * (4*A) := by
  classical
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
  obtain ⟨Y, hy, hcost⟩ := solve (Copies m) (parallel (close G L) m)
    (fun x => boosted w L x.1) (copy_count hc hb hW.le hn)
    (fun x => hu x.1) (copy_mass hc hw hb L)
  obtain ⟨X, hx, hsize⟩ := pull_parallel (m := m) (fun _ => Nat.succ_pos _) hu hy
  refine ⟨X \ L, pull_close (discard_expensive hc hw hb) hx, ?_⟩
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
    _ ≤ (4*W*A) * B := mul_le_mul_of_nonneg_right
        (hcost.trans (mul_le_mul_of_nonneg_right (copy_mass hc hw hb L) ha)) hb.le
    _ = _ := by change 4*W*A*B = B*(4*A)*W; ring

/-- Finite form of Theorem 29. All weights/costs nonnegative, with no positive
lower bound. The callback ranges over graphs with at most n(2n+1) vertices. -/
theorem reduce_unit (G : V → V → Prop) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (ha : 0 ≤ A)
    (solve : UnitBound (Fintype.card V * (2 * Fintype.card V + 1)) (4 * ∑ x, w x) A) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, c x ≤ bill c w * (4*A) := by
  let u : V → K := fun x => min (w x) 1
  have hu : ∀ x, 0 ≤ u x := fun x => le_min (hw x) zero_le_one
  have hbu : 0 ≤ bill c u := sum_nonneg (fun x _ => mul_nonneg (hc x) (hu x))
  have hu' : ∑ x, u x ≤ ∑ x, w x := sum_le_sum (fun _ _ => min_le_left _ _)
  have hbu' : bill c u ≤ bill c w := sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hc x)
  suffices ∃ X : Finset V, Cuts G u X ∧ ∑ x ∈ X, c x ≤ bill c u * (4*A) by
    obtain ⟨X, hx, hcost⟩ := this
    exact ⟨X, hx.of_far (fun _ _ => far_cap hw), hcost.trans
      (mul_le_mul_of_nonneg_right hbu' (by positivity))⟩
  rcases hbu.eq_or_lt with h | h
  · obtain ⟨X, hx, he⟩ := zero_bill hc hu h.symm G
    exact ⟨X, hx, by rw [he, ← h, zero_mul]⟩
  by_cases e : ∑ x, u x < 1
  · exact ⟨∅, small_total hu e G, by rw [sum_empty]; exact mul_nonneg hbu (by positivity)⟩
  have hn : ∑ x, u x ≤ (Fintype.card V : K) :=
    (sum_le_sum (s := univ) (fun x _ => show u x ≤ 1 from min_le_right _ _)).trans (by simp)
  apply reduce_positive G hc hu hn h (lt_of_lt_of_le zero_lt_one (le_of_not_gt e)) ha
  intro U i H f hN hf hF
  exact solve U H f hN hf (hF.trans (mul_le_mul_of_nonneg_left hu' (by norm_num)))

end Directed
