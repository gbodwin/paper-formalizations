import Better.Internal
namespace Better.Balls
universe u
variable {a b K K' E N F L : ℕ}

theorem Budget.enlarge (h : Budget.{u} K E b) (le : K ≤ K') : Budget.{u} K' E b := by
  intro W inst G P hp cap
  obtain ⟨J,sub,dist,size⟩ := h G P hp cap
  exact ⟨J,sub,dist,size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))⟩

theorem Internal.enlarge (h : Internal.{u} N K F E) (le : K ≤ K') :
    Internal.{u} N K' F E := by
  intro W inst G hn
  obtain ⟨J,e,span,size,err⟩ := h G hn
  exact ⟨J,e,span,size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)),err⟩

/-- The edge constant and error constant are chosen before the graph and
density. Taking 7a-th roots gives error O(n^(3/7+1/(7a)) E^(-9/7)). -/
def Guarantee (a C : ℕ) (regime : ℕ → ℕ → Prop) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℕ),
    0 < E → E^3 ≤ Fintype.card V → regime (Fintype.card V) E →
    ∃ (H : SimpleGraph V) (err : ℕ), H ≤ G ∧
      (∀ x y, H.edist x y ≤ G.edist x y + err) ∧
      H.edgeSet.ncard ≤ C*Fintype.card V*E ∧
      (err^7*E^9)^a ≤ C*(Fintype.card V)^(3*a+1)

theorem uniform (ha : 0 < a) (R : ℕ → ℕ → Prop) (K : ℕ)
    (bd : ∀ n E b : ℕ, 0 < E → E^3 ≤ n → R n E → b^7*E^3 ≤ 1024*n → Budget.{u} K E b) :
    ∃ C : ℕ, 0 < C ∧ Guarantee.{u} a C R := by
  let A := 14*a
  let B := K + internalK A
  let U := (1+2*B)*4^A
  let T := scaleConstant^a * (1+(256*112)^A)
  refine ⟨U+T+1,by omega,?_⟩
  intro V inst G E he range regime
  let n := Fintype.card V
  have hn : 0 < n := (pow_pos he 3).trans_le range
  have hA : 0 < A := by unfold A; omega
  obtain ⟨b,hb,lo,hi⟩ := choose_scale he range
  obtain ⟨D,hd,small,dil⟩ := choose_dilation hn hA
  have cap : Budget.{u} B E b :=
    Budget.enlarge (bd n E b he range regime hi) (Nat.le_add_right _ _)
  have aux : Internal.{u} n B (internalFactor D) E :=
    Internal.enlarge (internal_proved hA he dil) (Nat.le_add_left _ _)
  obtain ⟨H,⟨sub,span⟩,size⟩ := finite_spanner G hA hb he dil lo cap aux
  have factor : internalFactor D ^ (14*a) ≤ (256*112)^A * n := by
    unfold internalFactor
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ small
  refine ⟨H,_,sub,span,?_,?_⟩
  · have h : 1+2*B*E ≤ (1+2*B)*E := by rw [add_mul]; omega
    apply size.trans
    apply (Nat.mul_le_mul_right _ h).trans
    calc
      _ = U*n*E := by unfold U n; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : U ≤ U+T+1))
  · exact (error_rate hd small factor hi).trans
      (Nat.mul_le_mul_right _ (by omega : T ≤ U+T+1))

/-- Theorems 4 and 12, conditional range. Only Conjecture 11 is assumed. -/
theorem theorem_twelve (c : Conjecture.{u} K) (ha : 0 < a) :
    ∃ C : ℕ, 0 < C ∧ Guarantee.{u} a C (fun _ _ => True) :=
  uniform ha _ (2*K) (fun _ _ _ he _ _ _ => budget_of_conjecture c he)

/-- Theorem 4, large-E range. L may be any fixed range constant. -/
theorem theorem_four_high (ha : 0 < a) (L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ Guarantee.{u} a C (fun n E => n^2 ≤ L*E^13) :=
  uniform ha _ (36*(1+1024^2*L)) (fun _ _ _ he _ reg scale =>
    budget_high (upper_width he scale reg))

/-- The E=1 case gives a linear-size additive spanner. -/
theorem linear_spanner (ha : 0 < a) :
    ∃ C : ℕ, 0 < C ∧ Guarantee.{u} a C (fun _ E => E = 1) := by
  apply uniform ha _ 2
  rintro n _ b _ _ rfl _
  exact budget_one b

/-- Theorem 4, bounded-E range. The same linear-size construction works
throughout any fixed bounded interval of E. -/
theorem theorem_four_low (ha : 0 < a) (L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ Guarantee.{u} a C (fun _ E => E ≤ L) := by
  obtain ⟨C,pos,g⟩ := linear_spanner.{u} ha
  refine ⟨C+C*(L^9)^a,by omega,?_⟩
  intro V inst G E he range bound
  have h : 1^3 ≤ Fintype.card V := (Nat.pow_le_pow_left he 3).trans range
  obtain ⟨J,e,sub,span,size,err⟩ := g G 1 (by decide) h rfl
  refine ⟨J,e,sub,span,?_,?_⟩
  · exact size.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) he)
  · rw [one_pow,mul_one] at err
    rw [mul_pow]
    apply (Nat.mul_le_mul err (Nat.pow_le_pow_left (Nat.pow_le_pow_left bound 9) a)).trans
    rw [Nat.mul_right_comm C]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
end Better.Balls
