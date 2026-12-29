import Intervals.Prime
import PolynomialVFT.PrimeSearch

namespace PolynomialVFT.Interval

/-- Numerical largest prime up to n, or zero, with divisor-list slots. -/
def probe : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let prev := probe n
    (if trial (n+1) then n+1 else prev.1,prev.2+(n+1))

theorem probe_spec (n : ℕ) :
    (probe n).1 ≤ n ∧ ((probe n).1 = 0 ∨ (probe n).1.Prime) ∧
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ (probe n).1) ∧ 2*(probe n).2 = n*(n+1) := by
  induction n with
  | zero =>
    exact ⟨le_rfl,Or.inl rfl,fun p _ hp => hp,rfl⟩
  | succ n ih =>
    obtain ⟨hu,hp,hm,hc⟩ := ih
    rw [probe]
    dsimp only
    refine ⟨?_,?_,?_,by nlinarith only [hc]⟩
    · split <;> omega
    · split
      · exact Or.inr ((trial_iff _).mp (by assumption))
      · exact hp
    · intro p hpr hle
      split
      · exact hle
      · rename_i he
        exact hm p hpr (by
          by_contra! h
          have : p = n+1 := by omega
          subst p
          exact he ((trial_iff _).mpr hpr))

theorem choose_prime {q : ℕ} (hq : 2^71 ≤ q) :
    (probe (2*q)).1.Prime ∧ 12*q < 7*(probe (2*q)).1 ∧ (probe (2*q)).1 < 2*q ∧
    (probe (2*q)).2 = q*(2*q+1) := by
  obtain ⟨p,hp,hl,hu⟩ := interval (n:=2*q) (by omega)
  obtain ⟨ha,hb,hc,hd⟩ := probe_spec (2*q)
  have he := hc p hp hu
  have hf := hb.resolve_left (by omega)
  obtain ⟨j,hj⟩ := Nat.Prime.odd_of_ne_two hf (by omega)
  exact ⟨hf,by omega,by omega,by nlinarith only [hd]⟩

end PolynomialVFT.Interval
