import LocalError.Budget
import LocalError.LightTheorems

namespace LocalError.Network
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {T : Finset (Sym2 V)}
  {ε g : ℝ}

/-- Use the paper's per-vertex budget rule, with spent budget measured
in original units. The budget is d² M/n, where M is the tree weight. -/
theorem fundedRich (ht : N.Connected T) (hv : N.Valid T) (hg : 0 ≤ g)
    (eq : Fintype.card V*g = N.weight T) (d : ℕ) :
    ∃ I, N.Valid I ∧ T ⊆ I ∧ N.weight I ≤ (1+((d^2:ℕ):ℝ))*N.weight T ∧
      N.Rich I (N.mass T g) (N.weight T) (d*g) 1 := by
  obtain ⟨I,hI,inc,hcost,h⟩ := budgetInit hv (show 0 ≤ (d:ℝ)^2*g by positivity)
  refine ⟨I,hI,inc,hcost.trans ?_,?_⟩
  · rw [← eq,Nat.cast_pow]
    exact le_of_eq (by ring)
  intro u v a e W hw hM
  rw [one_mul]
  by_cases hW : (d:ℝ)*g ≤ W
  · refine ⟨N.ball T u W,hW.trans (ball_mass ht hg hM u),?_⟩
    exact fun _ hx => (mem_ball.mp hx).mono inc
  obtain ⟨A,_,hA,ha⟩ := h u v a e
  have hd : d ≤ A.card := by
    have hc : (d:ℝ) < (A.card:ℝ)+1 := by
      by_contra! hf
      have hmul := mul_le_mul hf (hw.trans (le_of_not_ge hW)) (N.pos _).le (Nat.cast_nonneg _)
      nlinarith
    exact_mod_cast (show (d:ℝ) ≤ (A.card:ℝ) from by
      have h' : d < A.card+1 := by exact_mod_cast hc
      exact_mod_cast (show d ≤ A.card by omega))
  refine ⟨A,?_,fun x hx => (ha x hx).weaken hw⟩
  calc
    _ ≤ (A.card:ℝ)*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hg
    _ = ∑ _x ∈ A, g := by simp
    _ ≤ _ := sum_le_sum (fun _ _ => N.mass_ge T g _)

variable [Nonempty V]

theorem budgetTheorem22 (h : ∀ s t, Nonempty (N.G.Walk s t)) (he : 0 < ε) :
    ∃ K, N.Spans univ K (4+ε) ∧ ∀ T, N.Valid T → N.Connected T →
      N.weight K ^ 3 ≤ (4*factor ε)^3 * (Fintype.card V:ℝ)^2 * N.weight T ^ 3 := by
  obtain ⟨T,hv,ht,hm⟩ := minimum h
  obtain ⟨d,hd,hn,hu⟩ := rounding (Fintype.card V) 3 (by decide) Fintype.card_pos
  have seed (g : ℝ) (hg : 0 ≤ g) (eq : Fintype.card V*g = N.weight T) :
      ∃ I, N.Valid I ∧ T ⊆ I ∧ N.weight I ≤ (1+((d^2:ℕ):ℝ))*N.weight T ∧
        N.Rich I (N.mass T g) (N.weight T) (d*g) 1 := by
    exact fundedRich ht hv hg eq d
  obtain ⟨K,hK,hc⟩ := lightBound ht hv he zero_le_one le_rfl
    d (d^2) hd (show 0 < d^2 by positivity) (by rw [show d*d^2=d^3 by ring]; exact hn) seed
  refine ⟨K,by simpa using hK,?_⟩
  intro U v c
  have hfac := factor_pos he
  have hweight := N.weight_nn U
  have hd' : (d:ℝ)^3 ≤ 2^3 * (Fintype.card V:ℝ) := by exact_mod_cast hu
  rw [Nat.cast_pow] at hc
  calc
    N.weight K^3 ≤ (factor ε * (d:ℝ)^2 * N.weight U)^3 := by
      exact pow_le_pow_left₀ (N.weight_nn K)
        (hc.trans (mul_le_mul_of_nonneg_left (hm U v c) (by positivity))) _
    _ = (factor ε * N.weight U)^3 * ((d:ℝ)^3)^2 := by ring
    _ ≤ (factor ε * N.weight U)^3 * (2^3*(Fintype.card V:ℝ))^2 := by gcongr
    _ = _ := by ring

end LocalError.Network
