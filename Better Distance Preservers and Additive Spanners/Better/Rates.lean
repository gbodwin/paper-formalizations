import Better.Replace
namespace Better.Balls
universe u
variable {n E b K L F D a : ℕ}

/-- Choose the least integral cube-root scale satisfying the purchase
budget. The upper estimate handles rounding even at E³ = n. -/
theorem choose_scale (he : 0 < E) (range : E^3 ≤ n) :
    ∃ b : ℕ, 0 < b ∧ 8*n ≤ b^7*E^3 ∧ b^7*E^3 ≤ 1024*n := by
  have hn : 0 < n := (pow_pos he 3).trans_le range
  have ex : ∃ b : ℕ, 8*n ≤ b^7*E^3 :=
    ⟨8*n,(Nat.le_self_pow (by decide : 7 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (pow_pos he _))⟩
  let b := Nat.find ex
  have lo : 8*n ≤ b^7*E^3 := Nat.find_spec ex
  have hb : 0 < b := by
    by_contra! bad
    rw [show b = 0 by omega] at lo
    simp at lo
    omega
  refine ⟨b,hb,lo,?_⟩
  by_cases one : b = 1
  · rw [one,one_pow,one_mul]; omega
  have h : (b-1)^7*E^3 < 8*n := Nat.lt_of_not_ge (Nat.find_min ex (show b-1 < b by omega))
  calc
    _ ≤ (2*(b-1))^7*E^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 128*((b-1)^7*E^3) := by ring
    _ ≤ _ := by omega

theorem choose_dilation (hn : 0 < n) (ha : 0 < a) :
    ∃ D : ℕ, 0 < D ∧ D^a ≤ n ∧ ∀ d : ℕ, d^a ≤ n → d ≤ D := by
  let p := fun d : ℕ => d^a ≤ n
  have one : p 1 := by simp only [p,one_pow]; exact hn
  let D := Nat.findGreatest p n
  have top (d : ℕ) (h : p d) : d ≤ D := by
    by_contra! out
    exact Nat.findGreatest_is_greatest (P := p) out
      ((Nat.le_self_pow ha.ne' d).trans h) h
  exact ⟨D,top 1 one,Nat.findGreatest_spec hn one,top⟩

theorem upper_width (he : 0 < E) (scale : b^7*E^3 ≤ 1024*n)
    (range : n^2 ≤ L*E^13) : b^2 ≤ (1024^2*L)*E := by
  have k : (b^2)^7 ≤ (1024^2*L)*E^7 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos he 6)
    calc
      _ = (b^7*E^3)^2 := by ring
      _ ≤ (1024*n)^2 := Nat.pow_le_pow_left scale _
      _ = 1024^2*n^2 := by ring
      _ ≤ 1024^2*(L*E^13) := Nat.mul_le_mul_left _ range
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  rw [mul_pow]
  exact k.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))

/-- The two-term bound of Theorem 10 suffices once the number of local
demands is at most a fixed multiple of E³. -/
theorem budget_high (width : b^2 ≤ L*E) : Budget.{u} (36*(1+L)) E b := by
  intro W inst G P hp cap
  obtain ⟨H,sub,eq,bound⟩ := Better.theorem_two G P
  refine ⟨H,sub,eq,?_⟩
  have p3 : P.card ≤ L*E^3 :=
    cap.trans ((Nat.mul_le_mul_right _ width).trans (by ring_nf; exact le_rfl))
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply bound.trans
  let m := Fintype.card W
  calc
    _ ≤ 36^3*(m^2*(m*E^3)+m^3*(L*E^3)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ p3))
    _ = 36^3*(1+L)*(E*m)^3 := by ring
    _ ≤ 36^3*(1+L)^3*(E*m)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    _ = _ := by unfold m; ring

def scaleConstant := 384^7 * 1024^3

theorem error_rate (hd : 0 < D) (dil : D^(14*a) ≤ n) (factor : F^(14*a) ≤ K*n)
    (scale : b^7*E^3 ≤ 1024*n) :
    (ErrorBound b D F ^ 7 * E^9)^a ≤ scaleConstant^a*(1+K)*n^(3*a+1) := by
  let M := max D F
  have md : D ≤ M := le_max_left _ _
  have mf : F ≤ M := le_max_right _ _
  have large : M^(14*a) ≤ (1+K)*n := by
    rw [add_mul,one_mul]
    unfold M
    rcases le_total D F with lo|lo
    · rw [max_eq_right lo]; omega
    rw [max_eq_left lo]; omega
  have m1 : multiplicity D ≤ 17*M := by unfold multiplicity; omega
  have m2 : D ≤ M^2 := md.trans (Nat.le_self_pow (by decide) _)
  have cost : ErrorBound b D F ≤ 384*b^3*M^2 := by
    have t := Nat.mul_le_mul mf m1
    have s := Nat.mul_le_mul_left (16*b^3) t
    have r := Nat.mul_le_mul_left (112*b^3) m2
    unfold ErrorBound allowance reachCost radiusCost
    nlinarith only [s,r]
  have err : ErrorBound b D F ^ 7 * E^9 ≤ scaleConstant*n^3*M^14 := by
    calc
      _ ≤ (384*b^3*M^2)^7*E^9 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cost _)
      _ = 384^7*(b^7*E^3)^3*M^14 := by ring
      _ ≤ 384^7*(1024*n)^3*M^14 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _))
      _ = _ := by unfold scaleConstant; ring
  apply (Nat.pow_le_pow_left err a).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  apply (Nat.mul_le_mul_left _ large).trans
  rw [pow_succ]
  exact le_of_eq (by ring)
end Better.Balls
