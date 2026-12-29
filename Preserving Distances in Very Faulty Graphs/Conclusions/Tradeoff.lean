import VeryFaulty.Chaining

namespace VeryFaulty.Unit.Tradeoff

/-- Reserve whole blocks of faults with strict exponent advantage. -/
theorem parameters (p r f : ℕ) (hp : 0 < p) (hu : p ≤ 2*r) (hf : 4*r ≤ p*f) :
    ∃ h q : ℕ, 0 < h ∧ 0 < q ∧ 2*h*q ≤ f ∧
      (2*r-p)*(h+1) < 2*h*r ∧ p*f ≤ 4*r*(2*q) := by
  let h := (2*r)/p
  have hh : 0 < h := Nat.div_pos hu hp
  have hlo : h*p ≤ 2*r := Nat.div_mul_le_self _ _
  have hhi : 2*r < (h+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have enough : 2*h ≤ f := by
    apply (Nat.mul_le_mul_left_iff hp).mp
    nlinarith
  let q := f/(2*h)
  have hq : 0 < q := Nat.div_pos enough (by omega)
  have qlo : 2*h*q ≤ f := Nat.mul_div_le _ _
  have qhi : f < (q+1)*(2*h) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*h)).mp (Nat.lt_succ_self _)
  refine ⟨h,q,hh,hq,qlo,?_,?_⟩
  · have eq : 2*r-p+p = 2*r := Nat.sub_add_cancel hu
    nlinarith [congrArg (fun a => a*(h+1)) eq]
  calc
    p*f ≤ p*((q+1)*(2*h)) := Nat.mul_le_mul_left _ qhi.le
    _ = (h*p)*(2*(q+1)) := by ring
    _ ≤ (2*r)*(2*(2*q)) := Nat.mul_le_mul hlo (by omega)
    _ = _ := by ring

theorem contradiction_size {n h q p r c m : ℕ} (hn : 0 < n)
    (hs : (2*r-p)*(h+1) < 2*h*r)
    (large : ((24*q*h)^(2*h))^r*c^(h+1) < n)
    (lower : n^(2*h) ≤ (24*q*h)^(2*h)*m^(h+1))
    (upper : m^r ≤ c*n^(2*r-p)) : False := by
  have bad : n^(2*h*r) < n^(2*h*r) := by
    calc
      n^(2*h*r) = (n^(2*h))^r := pow_mul _ _ _
      _ ≤ ((24*q*h)^(2*h)*m^(h+1))^r := Nat.pow_le_pow_left lower _
      _ = ((24*q*h)^(2*h))^r*(m^r)^(h+1) := by
        rw [mul_pow,← pow_mul m,← pow_mul m r,mul_comm (h+1) r]
      _ ≤ ((24*q*h)^(2*h))^r*(c*n^(2*r-p))^(h+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
      _ = ((24*q*h)^(2*h))^r*c^(h+1)*n^((2*r-p)*(h+1)) := by
        rw [mul_pow c,← mul_assoc,← pow_mul n]
      _ < n*n^((2*r-p)*(h+1)) :=
        Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos hn)
      _ = n^((2*r-p)*(h+1)+1) := by rw [pow_succ,mul_comm]
      _ ≤ n^(2*h*r) := Nat.pow_le_pow_right hn hs
  exact (lt_irrefl _ bad)

/-- v1 L25–35 and L123–127 with ε = p/r. The edge constant c may
depend on f and the exponent, and precedes the size threshold. -/
theorem linear_error (p r f c : ℕ) (hp : 0 < p) (hu : p ≤ 2*r) (hf : 4*r ≤ p*f) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Block, Fintype.card A.V = n ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H β, FT A.E H one {(A.s,A.t)} f β → H.card^r ≤ c*n^(2*r-p) →
        p*f ≤ 4*r*β := by
  obtain ⟨h,q,hh,hq,fit,hs,pay⟩ := parameters p r f hp hu hf
  refine ⟨max (6*q*(h+1)*(4*(h+1)+1)^(h+1)) (((24*q*h)^(2*h))^r*c^(h+1)+1),?_⟩
  intro n hn
  obtain ⟨minSize,large⟩ := max_le_iff.mp hn
  obtain ⟨A,sz,cl,ne,hard⟩ := theorem31 h q n hh hq minSize
  refine ⟨A,sz,cl,ne,?_⟩
  intro H β ok cap
  by_cases hb : 2*q ≤ β
  · exact pay.trans (Nat.mul_le_mul_left _ hb)
  refine (contradiction_size (by omega) hs large (hard H ⟨ok.1,?_⟩) cap).elim
  intro F sub count s t pair b path
  obtain ⟨a,w,ha⟩ := ok.2 sub (count.trans fit) pair path
  exact ⟨a,w,by omega⟩

end VeryFaulty.Unit.Tradeoff
