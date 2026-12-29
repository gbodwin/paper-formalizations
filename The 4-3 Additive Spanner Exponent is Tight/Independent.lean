import Shorter
import Details
import Layered

/-! Public consumers of the two footnotes and appendix, with the size and
error budgets written in the final graph order. -/
namespace Independent
open AdditiveLB
theorem two_lengths (k : ℕ) :
    @Shorter.radius Shorter.steps k = 2*k ∧ @Shorter.radius Shorter.internal k = 2*k+1 :=
  ⟨rfl,rfl⟩

theorem shorter (c : Shorter.Convention) (ε : ℝ) (he : 0 < ε) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ N : ℕ, ∃ n ≥ N,
      Hard (Fin n) (C*(n:ℝ)^(4/3-ε)) (D*(n:ℝ)^δ)) ∧
    (∃ δ : ℝ, 0 < δ ∧ NoCode (1+δ) (1/22-ε)) := by
  obtain ⟨a,ha,f⟩ := @Shorter.four_thirds c ε he
  obtain ⟨b,hb,g⟩ := @Shorter.one_twenty_second c ε he
  exact ⟨⟨a,ha,labelled f⟩,⟨b,hb,lists g⟩⟩

/-- Volumes and direction counts are conditional external data. The variables
r and s denote the exponents of the direction radius and the distance,
u the direction-count exponent, q the base pair-count exponent. -/
theorem dimensions (d : ℕ) (hd : 2 ≤ d) (r s u q : ℝ)
    (volume : (d:ℝ)*(r+s) = 1)
    (directions : ((d:ℝ)+1)*u ≤ (d:ℝ)*(d-1)*r)
    (starts : q ≤ 1-s+u) (pos : 0 ≤ s) (budget : 1+q+2*s ≤ 2*q) :
    22*s ≤ 1+q+2*s ∧ (22*s = 1+q+2*s → (d = 3 ∨ d = 4) ∧ q = 11/9 ∧ s = 1/9) := by
  apply Details.optimum d hd q s
  refine ⟨pos,?_,budget⟩
  have hv := congrArg (fun x : ℝ ↦ ((d:ℝ)-1)*x) volume
  have hs := mul_le_mul_of_nonneg_left starts (by positivity : 0 ≤ (d:ℝ)+1)
  linarith

/-- The exponents printed in Theorem 7 give exactly the d=3 boundary. -/
theorem third (s q : ℝ) :
    ((3:ℝ)+1)*q + ((3:ℝ)^2+1)*s = 2*3 ↔ s = 3/5-2*q/5 := by
  constructor <;> intro h <;> linarith

theorem appendix (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ k : ℕ,
      0 < k ∧ (N:ℝ)^δ ≤ 2*k ∧
      Nonempty (Layered.Free (Fin ⌈(N:ℝ)^(1-ε)⌉₊) N k) := by
  let d := max 3 ⌈3/ε⌉₊
  have hd : 3 ≤ d := le_max_left _ _
  have hu : 3/ε ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈3/ε⌉₊))
  have h : 0 < d := by omega
  refine ⟨(↑(2*d^2 : ℕ):ℝ)⁻¹,by positivity,fun i ↦ ?_⟩
  obtain ⟨N,hN,k,hk,eq,f,bounds,avg⟩ :=
    Details.original_digits ε hd ((div_le_iff₀ he).mp hu) i
  have lo : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨N,hN,k,hk,by rw [eq]; linarith,⟨⟨f,bounds,avg⟩⟩⟩
end Independent
