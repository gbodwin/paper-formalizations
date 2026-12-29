import VFTEmulators.PolicyPathAndBonus
namespace VFTEmulators.Policy.Input
open Finset Law
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
  (X : Input V) (f : ℕ)
local notation "N" => Fintype.card V

/-- Pinned Lemmas 2.4 and 2.5 for each fixed policy admitted by Policy.Input on the same event.
The first count even permits counting both orientations of each middle.
The second includes all distinct sampled edges, also those already in S. -/
theorem lemmas_2_4_2_5 (hf : 0 < f) (hfn : f ≤ N) :
    let hn := hf.trans_le hfn
    let law := paperCoin f hf hn
    let s := scale N f
    ∃ B : Finset (Coins V 2), ((N:ℝ)+1)^7 * prob law B ≤ 1 ∧
    ∀ w ∉ B, let S := X.S f w
      2*(mu S X.rank (X.fault f w):ℝ) ≤ s^2*S.card + (N:ℝ)^2*f*excess N ∧
      ((X.bonusEdges f w).card:ℝ) ≤ 129*S.card + 24*((N:ℝ)^2*f/s^2)*overhead N := by
  intro hn law s
  let d := ⌈s⌉₊
  have hs : 1 ≤ s := atLeast f hf hn
  have sp : 0 < s := zero_lt_one.trans_le hs
  have small : s ≤ (N:ℝ) := by
    apply (pow_le_pow_iff_left₀ sp.le (Nat.cast_nonneg _) (by decide : 3 ≠ 0)).mp
    unfold s
    rw [cube]
    have h : N*f ≤ N^3 := calc
      _ ≤ N*N := Nat.mul_le_mul_left _ hfn
      _ ≤ N*N*N := Nat.le_mul_of_pos_right _ hn
      _ = _ := by ring
    exact_mod_cast h
  have sb : s ≤ (d:ℝ) := Nat.le_ceil _
  have bp : (0:ℝ) < d := sp.trans_le sb
  have dp : 0 < d := by exact_mod_cast bp
  have ds : (d:ℝ) ≤ 2*s := by
    have l : (d:ℝ) < s+1 := Nat.ceil_lt_add_one sp.le
    linarith
  have scale0 : N*f ≤ d^3 := by
    have h := pow_le_pow_left₀ sp.le sb 3
    unfold s at h
    rw [cube] at h
    exact_mod_cast h
  have p : law.p 0 = 1/s^2 := rfl
  have lower : 1/((d^2:ℕ):ℝ) ≤ law.p 0 := by
    rw [p,Nat.cast_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ sp.le sb _)
  have upper : law.p 0 ≤ 4/((d^2:ℕ):ℝ) := by
    rw [p,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ bp.le ds 2]
  obtain ⟨B,hb,high⟩ := Law.high law (X.predictable f (d := 2)) (by positivity) upper (L N)
  refine ⟨B ∪ X.exceptions f d,?_,?_⟩
  · have l : (2:ℝ)*((N:ℝ)+1)^7 ≤ 2^L N := by
      have z : 2*(N+1)^7 ≤ 2^L N := by
        apply le_trans _ (logbig N).le
        rw [show 8 = 7+1 by decide,pow_succ,mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast z
    have h (S : Finset (Coins V 2)) (r : 2^L N * prob law S ≤ 1) :
        2*((N:ℝ)+1)^7 * prob law S ≤ 1 :=
      (mul_le_mul_of_nonneg_right l (sum_nonneg fun _ _ => wp ..)).trans r
    apply (mul_le_mul_of_nonneg_left (prob_add ..) (by positivity : (0:ℝ) ≤ ((N:ℝ)+1)^7)).trans
    linarith only [h B hb,h _ (X.probability f law hf dp lower)]
  intro w good
  have bad := not_or.mp (mt mem_union.mpr good)
  have a := (X.exact_bounds f w hf hn dp scale0 bad.2).1
  have b := high w bad.1 _ a
  have z := path_estimate f (show 128*((X.S f w).card/128) ≤ (X.S f w).card by omega) s hf hs small ds (X.sharp f w hf bad.2)
  refine ⟨?_,
    bonus_estimate f s hn hs (cube N f) ds ((X.bonuses f w).trans (Nat.add_le_add_left b _))⟩
  unfold excess
  push_cast
  exact z
end
end VFTEmulators.Policy.Input
