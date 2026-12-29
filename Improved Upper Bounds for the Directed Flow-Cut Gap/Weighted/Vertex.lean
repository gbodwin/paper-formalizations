import Weighted.Heavy
namespace Directed.Weighted
open Finset

def cube (m : ℕ) := 2^(m.log2/3+1)
theorem cube_spec (m : ℕ) (p : 0 < m) : 1 ≤ cube m ∧ m ≤ cube m ^ 3 ∧ cube m ^ 3 ≤ 8*m := by
  unfold cube
  rw [← pow_mul]
  refine ⟨one_le_pow₀ (by decide),Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  calc
    _ ≤ 2^(3+m.log2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 8*m := by rw [pow_add]; exact Nat.mul_le_mul_left 8 (Nat.log2_self_le p.ne')

variable {V K : Type} [Fintype V] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s r : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G] {c w : V → K}

def vertex (c w : V → K) (C : ℕ) : Plan (Finset V) :=
  let t : K := cube (Fintype.card V)
  if t^2 ≤ ∑ x, w x then heavy G c w t C else weight G c w C

theorem vertex_spec (C : ℕ) (cap : Cap N A) (hn : 1 ≤ n) (low : n ≤ Fintype.card V)
    (up : budget (Fintype.card V) ≤ N) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hr : 1 ≤ r) (hi : (Fintype.card V:K) ≤ r^3) (hs : 0 ≤ s) (hW : ∑ x, w x ≤ s^2) :
    Good C n N (vertex G c w C) (Cuts G w)
      (fun X => ∑ x ∈ X, c x ≤ bill c w * (96*A*min r s)) := by
  let t : K := cube (Fintype.card V)
  obtain ⟨p,a,b⟩ := cube_spec (Fintype.card V) (hn.trans low)
  have ht : 1 ≤ t := by unfold t; exact_mod_cast p
  have a' : (Fintype.card V:K) ≤ t^3 := by unfold t; exact_mod_cast a
  have b' : t^3 ≤ 8*(Fintype.card V:K) := by unfold t; exact_mod_cast b
  have rp : 0 < r := by linarith
  have tp : 0 < t := by linarith
  have u : t ≤ 2*r :=
    (pow_le_pow_iff_left₀ tp.le (by positivity) (by decide : 3 ≠ 0)).mp (by linarith)
  have nn : 0 ≤ bill c w := sum_nonneg (fun x _ => mul_nonneg (hc x) (hw x))
  unfold vertex
  dsimp only
  split
  next h =>
    have y := le_of_sq_le_sq (show t^2 ≤ s^2 from h.trans hW) hs
    have l : t ≤ 2*min r s := by rw [mul_min_of_nonneg _ _ (by norm_num : (0:K) ≤ 2)]; exact le_min u (by linarith)
    apply (heavy_spec G C cap hn low up hc hw ht a').weaken
    intro X g
    exact g.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left l (by positivity : (0:K) ≤ 48*A)).trans_eq (by ring)) nn)
  next h =>
    have l : min t s ≤ 2*min r s := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:K) ≤ 2)]
      exact le_min ((min_le_left ..).trans u) ((min_le_right ..).trans (by linarith))
    have z : ∑ x, w x ≤ (min t s)^2 := by
      rcases le_total t s with e|e
      · rw [min_eq_left e]; exact (lt_of_not_ge h).le
      rw [min_eq_right e]; exact hW
    apply (weight_spec G C cap hn low up hc hw (le_min tp.le hs) z).weaken
    intro X g
    refine g.trans (mul_le_mul_of_nonneg_left ?_ nn)
    have f : 0 ≤ min r s := le_min rp.le hs
    nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg A), mul_nonneg (Nat.cast_nonneg A) f]
end Directed.Weighted
