import Spanning.LevelRatio

namespace Spanning.Levels
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ : K} {N : ℕ}

omit [Field K] [IsStrictOrderedRing K] [FloorSemiring K] in
theorem smallest_slope (f : ℕ → K) (h : 1 ≤ N) :
    ∃ a, 0 < a ∧ a ≤ N ∧ ∀ x, 0 < x → x ≤ N → f a ≤ f x := by
  induction N,h using Nat.le_induction with
  | base =>
    exact ⟨1,by decide,le_rfl,fun x p e => by rw [show x = 1 by omega]⟩
  | succ n _ ih =>
    obtain ⟨a,ap,le,best⟩ := ih
    rcases le_total (f a) (f (n+1)) with low|high
    · refine ⟨a,ap,by omega,fun x p e => ?_⟩
      by_cases z : x = n+1
      · exact z.symm ▸ low
      · exact best x p (by omega)
    · refine ⟨n+1,by omega,le_rfl,fun x p e => ?_⟩
      by_cases z : x = n+1
      · rw [z]
      · exact high.trans (best x p (by omega))

/-- Encode all the ceilings for numerators up to N at once. B/A is
the least upper endpoint ceil(x/ρ)/x among the positive numerators.
It produces the same ceilings, even when an endpoint is attained. -/
theorem encode_ceilings (h : 1 ≤ N) (hp : 1 ≤ ρ) :
    ∃ A B : ℕ, 0 < B ∧ B ≤ A ∧ A ≤ N ∧
      ∀ x : ℕ, x ≤ N → (x*B+A-1)/A = ⌈(x:K)/ρ⌉₊ := by
  let m := fun x : ℕ => ⌈(x:K)/ρ⌉₊
  obtain ⟨A,ap,le,best⟩ := smallest_slope (fun x => (m x:K)/x) h
  have p : (0:K) < A := by exact_mod_cast ap
  have pos := zero_lt_one.trans_le hp
  have bp : 0 < m A := Nat.ceil_pos.mpr (div_pos p pos)
  have ba : m A ≤ A := Nat.ceil_le.mpr ((div_le_iff₀ pos).mpr (le_mul_of_one_le_right p.le hp))
  refine ⟨A,m A,bp,ba,le,fun x u => ?_⟩
  apply le_antisymm
  · rw [div_ceil_le ap]
    by_cases xp : 0 < x
    · have a := (div_le_div_iff₀ p (show (0:K) < x by exact_mod_cast xp)).mp (best x xp u)
      rw [mul_comm,mul_comm A]
      exact_mod_cast a
    · simp [Nat.eq_zero_of_not_pos xp]
  · rw [Nat.ceil_le,div_le_iff₀ pos]
    let t := (x*m A+A-1)/A
    have a : x*m A ≤ A*t := (div_ceil_le ap).mp le_rfl
    have b : (A:K) ≤ m A*ρ := (div_le_iff₀ pos).mp (Nat.le_ceil _)
    apply le_of_mul_le_mul_right _ (show (0:K) < m A by exact_mod_cast bp)
    calc
      _ ≤ (A:K)*t := by exact_mod_cast a
      _ ≤ (m A:K)*ρ*t := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)
      _ = _ := by unfold t; ring

end Spanning.Levels
