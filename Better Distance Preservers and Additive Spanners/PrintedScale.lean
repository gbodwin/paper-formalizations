import PrintedRun
namespace Better.Balls
open Finset
universe u

theorem power_dilation {ε : ℝ} {n D a : ℕ}
    (ha : 0 < a) (hn : 0 < n) (sl : 1 ≤ ε*a) (small : D^a ≤ n) :
    (D:ℝ) ≤ (n:ℝ)^ε := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) ha.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact (show (D:ℝ)^a ≤ n by exact_mod_cast small).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn) sl)

theorem threshold_room {ε : ℝ} {n D a b : ℕ}
    (ha : 0 < a) (sl : 1 ≤ ε*a) (small : D^a ≤ n) (hd : 2 ≤ D) :
    allowance b D (internalFactor D) ≤ ⌊(b:ℝ)^3*(n:ℝ)^(26*ε)⌋₊ := by
  have hn : 0 < n := (pow_pos (by omega : 0 < D) a).trans_le small
  have m : multiplicity D ≤ 17*D := by unfold multiplicity;omega
  have num : allowance b D (internalFactor D) ≤ b^3*D^26 := by
    have l : D ≤ D^2 := Nat.le_self_pow (by decide) _
    have c : 2^24 ≤ D^24 := Nat.pow_le_pow_left hd _
    unfold allowance reachCost internalFactor radiusCost
    calc
      _ ≤ 2*(8*(256*112*D)*b^3*(17*D)+6*(8*(b^3*D^2))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ m)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l))))
      _ = b^3*D^2*7798880 := by ring
      _ ≤ b^3*D^2*D^24 := Nat.mul_le_mul_left _ (le_trans (by decide) c)
      _ = _ := by ring
  apply Nat.le_floor
  have h := pow_le_pow_left₀ (by positivity) (power_dilation ha hn sl small) 26
  rw [← Real.rpow_mul_natCast (by positivity)] at h
  rw [mul_comm (26:ℝ)]
  push_cast at h
  exact (show (allowance b D (internalFactor D):ℝ) ≤ (b:ℝ)^3*(D:ℝ)^26
    by exact_mod_cast num).trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- For every sufficiently large input, the *printed* comparison at c = 26,
all positive integer densities and beta = b³, with no optimization of beta.
Every list admits a legal execution and every execution has the stated payment. -/
theorem source_sweep (conj : PreserverConjecture.{u}) {ε : ℝ} (pos : 0 < ε) :
    ∃ a K : ℕ, 0 < a ∧ 1 ≤ ε*a ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      2^a ≤ Fintype.card V → ∀ b E : ℕ, 0 < b → 0 < E →
      ∃ (D : ℕ) (H : SimpleGraph V)
        (I : Initial G H a b D E (2*K+internalK a) (internalFactor D) (b*E) (b^2*E)),
        let T := ⌊(b:ℝ)^3*(Fintype.card V:ℝ)^(26*ε)⌋₊
        (D:ℝ) ≤ (Fintype.card V:ℝ)^ε ∧
        Classified I (fun r m => PrintedLarge r E m) ∧
        H.edgeSet.ncard ≤ (1+(2*K+internalK a)*E)*(4^a*Fintype.card V) ∧
        (∀ qs, ∃ P, Checked I T qs P) ∧
        ∀ qs P, Checked I T qs P →
        ∃ J : SimpleGraph V, J ≤ G ∧
          (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*4^a*Fintype.card V +
            (8*K:ℝ)*4^a*((Fintype.card V:ℝ)^(5/3:ℝ)/(((b:ℝ)^3)^(14/9:ℝ)*E)) ∧
          (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
          ((∀ p, p ∈ qs) → Spans G (H ⊔ J) (2*radiusCost b D+T)) := by
  obtain ⟨K,c⟩ := conjecture_cubes conj
  obtain ⟨a,ha,sl⟩ := epsilon_index pos
  refine ⟨a,K,ha,sl,?_⟩
  intro V inst G big b E hb he
  have hn : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) big
  obtain ⟨D,_,small,dil⟩ := choose_dilation hn ha
  obtain ⟨H,I,size,classif⟩ := printed_sixteen c G ha he dil b
  have room := threshold_room (b := b) ha sl small (dil 2 big)
  exact ⟨D,H,I,power_dilation ha hn sl small,classif,size,checks_exist I _ hb,
    fun _ _ run => run.cost room c hb he⟩
end Better.Balls
