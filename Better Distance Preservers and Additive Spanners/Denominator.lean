import General
namespace Better.Balls
open Real
universe u
variable {a b : ℝ} {K : ℕ}

/-- If the denominator is negative the displayed formula can force zero
error at unit density. The same rectangular demands rule this out. -/
theorem negative_fails (pres : Single.{u} a b K) (neg : 3*b-a+1 < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 0 < C → ¬ Tradeoff.{u} ε C (formula a b) := by
  have z := dense_necessary pres
  let t := (2*b+a-1)/(3*b-a+1)
  have ht : t < 0 := div_neg_of_pos_of_neg (by linarith) neg
  refine ⟨-t/2,by linarith,?_⟩
  intro C hc sp
  obtain ⟨n,big,all⟩ := power_witness (2*C+1) C (show -t/2+t < 0 by linarith)
  have size : (Fintype.card (Grid.{u} n n):ℝ) = (n:ℝ)+n := by simp [Grid]
  obtain ⟨P,_,force⟩ := rectangle_lower.{u} n n
  have hi : 1 ≤ (Fintype.card (Grid.{u} n n):ℝ)^(1/3:ℝ) := by
    rw [size]
    exact one_le_rpow (by linarith) (by norm_num)
  obtain ⟨H,d,_,service,cost,err⟩ := sp (⊤ : SimpleGraph (Grid.{u} n n)) 1 le_rfl hi
  obtain ⟨pos,small⟩ := all ((n:ℝ)+n) (by simp)
  rw [rpow_zero,rpow_add pos] at small
  rw [size,formula,one_rpow,div_one,mul_assoc] at err
  have less : (d:ℝ) < 1 := err.trans_lt small
  have zero : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast less))
  rw [zero] at service
  have lb : (n:ℝ)*n ≤ H.edgeSet.ncard := by
    exact_mod_cast force H (fun p _ => by simpa using service p.1 p.2)
  rw [size,mul_one] at cost
  nlinarith [show 0 < (n:ℝ) by linarith]

/-- The exponent pair (5,1) admits the elementary full graph bound. -/
theorem loose_preserver : Single.{u} 5 1 1 := by
  intro V inst G P
  by_cases hp : P.card = 0
  · refine ⟨⊥,bot_le,?_,?_⟩
    · simp [Finset.card_eq_zero.mp hp]
    simp [hp]
  refine ⟨G,le_rfl,fun _ _ => rfl,?_⟩
  have bd := edge_limit G
  have aux : (G.edgeSet.ncard:ℝ) ≤ (Fintype.card V:ℝ)^2 := by exact_mod_cast bd
  have pp : 1 ≤ (P.card:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have pos : 1 ≤ (Fintype.card V:ℝ) := by
    obtain ⟨p,_⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨p.1⟩)
  rw [Nat.cast_one,one_mul,rpow_one,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,rpow_natCast]
  exact aux.trans ((pow_le_pow_right₀ pos (by decide : 2 ≤ (5:ℕ))).trans
    ((le_mul_of_one_le_right (by positivity) pp).trans (le_add_of_nonneg_left (by positivity))))

theorem unqualified_formula_fails :
    Single.{u} 5 1 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ C : ℝ, 0 < C → ¬ Tradeoff.{u} ε C (formula 5 1) :=
  ⟨loose_preserver,negative_fails loose_preserver (by norm_num)⟩
end Better.Balls
