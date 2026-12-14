import OnlineReachabilityPreservers.WidePathHeavyIntervals

/-! Theorem 43 bounds the score at every possible exit through
the small budgets. Each counted interval costs at most six bits. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
variable {n p k s : ℕ}

theorem room (pos : 1 ≤ s) (low : 2^(400*s) ≤ n) (cap : p ≤ 2^(532*s)) :
    2^20*p ≤ n^2 := by
  apply (Nat.mul_le_mul_left _ cap).trans
  apply le_trans _ (Nat.pow_le_pow_left low 2)
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem growth :
    ∃ C : ℕ, ∀ {s n p k : ℕ}, 4 ≤ k → 1 ≤ s → 2^(400*s) ≤ n → n ≤ 2^(400*s+401) →
      0 < p → p ≤ 2^(532*s) → ∀ rows : Rows n p, Valid k rows →
      mass rows ^ 7 ≤ 2^(C+2824*s+6*(scales n p k).card)*p^2 := by
  obtain ⟨D,base⟩ := base_score
  let C := D+56
  refine ⟨C,?_⟩
  intro s n p k four pos low up
  have many : 64 ≤ n := (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 6 ≤ 400*s)).trans low
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp cap rows ok
    by_cases early : p ≤ 2*n
    · exact (base four up hp early rows ok).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by unfold C;omega)))
    by_cases thin : mass rows ≤ 160*p
    · exact small cap thin (by unfold C;omega)
    by_cases good : Box n p k
    · obtain ⟨part,nd,free,ratio⟩ := Wide.halve_rows (by omega) rows ok.1 ok.2
      have high := ih (p/2) (by omega) (by omega) (by omega) part ⟨nd,free⟩
      have paid := Wide.step_estimate (C:=2^(C+2824*s+6*(scales n (p/2) k).card))
        (by positivity) hp ratio high
      have count := step (by omega : 2*n < p) good
      rw [← pow_add] at paid
      exact paid.le.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨a,lt,pa,part,legal,gain⟩ := drop four (by omega) hp
      (room pos low cap) rows ok (by omega) good
    have high := ih a lt pa (lt.le.trans cap) part legal
    have cnt := card_le_card (mono (n:=n) (k:=k) lt.le)
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^2 from Nat.pow_pos pa)
    apply gain.le.trans
    apply (Nat.mul_le_mul_right (p^2) high).trans
    rw [mul_right_comm _ (a^2)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))

end OnlineReachabilityPreservers.Above
