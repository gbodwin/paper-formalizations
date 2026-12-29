import Better.RimDesign
namespace Better.Balls
universe u
variable {a : ℕ} {ε : ℝ}

/-- The graph restriction contains only a cover and its geometry. It contains no spanner, ledger or oracle. -/
def HasRimDesign {V : Type u} [Fintype V] (G : SimpleGraph V) (a E : ℕ) :=
  ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ D^(14*a) ≤ Fintype.card V ∧
    (∀ d : ℕ, d^(14*a) ≤ Fintype.card V → d ≤ D) ∧
    8*Fintype.card V ≤ b^7*E^3 ∧ b^7*E^3 ≤ 1024*Fintype.card V ∧
    Nonempty (RimDesign G (14*a) b D E)

theorem HasDesign.weaken {V : Type u} [Fintype V] {G : SimpleGraph V} {e : ℕ}
    (h : HasDesign G a e) : HasRimDesign G a e := by
  obtain ⟨b,D,hb,hd,small,maximal,lo,hi,⟨A⟩⟩ := h
  exact ⟨b,D,hb,hd,small,maximal,lo,hi,⟨A.forgetPacking⟩⟩

theorem rim_rate (ha : 0 < a) (slack : 1 ≤ ε*a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
      1 ≤ E → E ≤ (Fintype.card V : ℝ)^(1/3:ℝ) → HasRimDesign G a ⌊E⌋₊ →
      ∃ (H : SimpleGraph V) (d : ℕ), H ≤ G ∧
        (∀ x y, H.edist x y ≤ G.edist x y + d) ∧
        (H.edgeSet.ncard : ℝ) ≤ C*Fintype.card V*E ∧
        (d : ℝ) ≤ C*(Fintype.card V : ℝ)^(3/7+ε) / E^(9/7:ℝ) := by
  let A := 14*a
  let U := (1+(internalK A+6))*4^A
  let T := scaleConstant^a*(1+(256*112)^A)
  let C := U+T+1
  have hc : 0 < C := by unfold C; omega
  refine ⟨(2:ℝ)^9*C,by positivity,?_⟩
  intro V inst G E he _ design
  obtain ⟨b,D,hb,hd,dn,dil,lo,hi,⟨shape⟩⟩ := design
  have pos := (Nat.one_le_floor_iff E).mpr he
  have hA : 0 < A := by unfold A; omega
  have hn : 0 < Fintype.card V := lt_of_lt_of_le (pow_pos hd _) dn
  obtain ⟨H,⟨sub,dist⟩,cost⟩ := shape.finite hb pos lo (internal_proved hA pos dil)
  have factor : internalFactor D^(14*a) ≤ (256*112)^A*Fintype.card V := by
    unfold internalFactor
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ dn
  have err := error_rate hd dn factor hi
  refine ⟨H,_,sub,dist,?_,real_error ha slack hc hn he
    (err.trans (Nat.mul_le_mul_right _ (show T ≤ C by unfold C; omega)))⟩
  have sz : H.edgeSet.ncard ≤ U*Fintype.card V*⌊E⌋₊ := by
    apply cost.trans
    have q : 1+(internalK A+6)*⌊E⌋₊ ≤ (1+(internalK A+6))*⌊E⌋₊ := by
      rw [add_mul 1,one_mul]; omega
    apply (Nat.mul_le_mul_right _ q).trans
    unfold U A
    ring_nf
    exact le_rfl
  have s : (H.edgeSet.ncard:ℝ) ≤ (U:ℝ)*Fintype.card V*⌊E⌋₊ := by exact_mod_cast sz
  have u : (U:ℝ) ≤ C := by exact_mod_cast (show U ≤ C by unfold C; omega)
  apply s.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith : (U:ℝ) ≤ 2^9*C) (by positivity))
    (Nat.floor_le (by linarith)) (by positivity) (by positivity)
end Better.Balls
