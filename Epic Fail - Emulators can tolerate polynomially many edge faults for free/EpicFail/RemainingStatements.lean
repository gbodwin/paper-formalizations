import EpicFail.Statements
noncomputable section
namespace EpicFail.Review
open EpicFail.Bounds
variable {V : Type} [DecidableEq V] [Fintype V] {k f : ℕ}

theorem one_one_upper (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) (hk : 0 < k) :
    ∃ H, Spanner E H w (2*k-1) ∧
      (H.card : ℝ) ≤ 4 * (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  obtain ⟨H,sp,cap⟩ := Baseline.upper E w hs hk
  exact ⟨H,sp,by simpa using real_base hk cap⟩

theorem one_one_lower (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (hk : 0 < k)
    (high : Baseline.HighGirth E k) {c : ℝ}
    (many : c * (Fintype.card V : ℝ)^(1+1/(k : ℝ)) ≤ E.card) :
    ∀ H, Emulator E H Short.unit (2*k-1) →
      c * (Fintype.card V : ℝ)^(1+1/(k : ℝ)) ≤ H.card * (↑(2*k-1 : ℕ) : ℝ) := by
  intro H h
  exact many.trans (by exact_mod_cast Baseline.lower hs high hk h)

theorem one_six_upper (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V)
    (hf : 1 ≤ f) :
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H, WalkEFT E H hs ht w f 3 ∧
      (H.card : ℝ) ≤ 16*((Fintype.card V : ℝ)^(3/2 : ℝ)*(f : ℝ)^(1/2 : ℝ)) := by
  obtain ⟨H,sub,eft,le⟩ := Two.theorem_one_six_upper E w hs hf
  have cap : H.card^2 ≤ 16^2*((Fintype.card V)^3*f^1) := by
    rw [pow_one,← mul_assoc]
    exact le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have result := real_term (a := 3/2) (b := 1/2) (by decide) (by norm_num) (by norm_num) cap
  exact ⟨H,sub,fun x hx => hs x (sub hx),(walk_iff _ _).mpr eft,by simpa using result⟩

theorem one_six_lower (n f : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) (hlt : f < n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W),
      Fintype.card W = n ∧ ∃ E : Edges W, ∃ hs : ∀ x, s(x,x) ∉ E,
        ∀ H, ∀ ht : ∀ x, s(x,x) ∉ H, WalkEFT E H hs ht Short.unit f 3 →
          (n : ℝ)^(3/2 : ℝ)*(f : ℝ)^(1/2 : ℝ) ≤ 272*H.card := by
  obtain ⟨W,i,j,hw⟩ := Incidence.theorem_eight_two n f hn hf hlt
  obtain ⟨sz,E,hs,cap⟩ := hw
  refine ⟨W,i,j,sz,E,hs,?_⟩
  intro H ht h
  have bound : n^3*f ≤ 272^2*H.card^2 :=
    (cap H ht ((walk_iff _ _).mp h)).trans (Nat.mul_le_mul_right _ (by decide))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg f)]
  rw [show (3/2 : ℝ)*↑(2 : ℕ) = ↑(3 : ℕ) by norm_num,
    show (1/2 : ℝ)*↑(2 : ℕ) = 1 by norm_num,Real.rpow_natCast,Real.rpow_one]
  exact_mod_cast bound

theorem one_seven (n f k : ℕ) (hn : 2 ≤ n) (hf : f < n) :
    ∃ E : Edges (Fin n), ∃ hs : ∀ x, s(x,x) ∉ E,
      ∀ H, ∀ ht : ∀ x, s(x,x) ∉ H, WalkEFT E H hs ht Short.unit f (2*k-1) →
        (n : ℝ)*f ≤ 8*H.card := by
  obtain ⟨E,hs,cap⟩ := theorem_one_seven n f k hn hf
  refine ⟨E,hs,?_⟩
  intro H ht h
  exact_mod_cast cap H ((walk_iff _ _).mp h)

end EpicFail.Review
