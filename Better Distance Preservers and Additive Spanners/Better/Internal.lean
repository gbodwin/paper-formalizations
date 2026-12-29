import Better.Forest
namespace Better.Balls
universe u
variable {a n E k b D N : ℕ}

theorem cube_up (he : 0 < E) : ∃ k : ℕ, 0 < k ∧ E ≤ k^3 ∧ k^3 ≤ 8*E := by
  have ex : ∃ k : ℕ, E ≤ k^3 := ⟨E,Nat.le_self_pow (by decide) _⟩
  let k := Nat.find ex
  have low : E ≤ k^3 := Nat.find_spec ex
  have pos : 0 < k := by
    by_contra! bad
    rw [show k = 0 by omega] at low
    simp at low
    omega
  refine ⟨k,pos,low,?_⟩
  by_cases one : k = 1
  · rw [one,one_pow]; omega
  have prev : (k-1)^3 < E := Nat.lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  apply (Nat.pow_le_pow_left (show k ≤ 2*(k-1) by omega) 3).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left 8 prev.le

theorem first_scale (hk : 0 < k) (hn : 0 < n) (small : k^3 ≤ 8*n) :
    ∃ b : ℕ, 0 < b ∧ 512*n ≤ b^6*k^3 ∧ b^6*k^3 ≤ 32768*n := by
  have ex : ∃ b : ℕ, 512*n ≤ b^6*k^3 :=
    ⟨512*n,(Nat.le_self_pow (by decide : 6 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (pow_pos hk _))⟩
  let b := Nat.find ex
  have lo : 512*n ≤ b^6*k^3 := Nat.find_spec ex
  have hb : 0 < b := by
    by_contra! bad
    rw [show b = 0 by omega] at lo
    simp at lo
    omega
  refine ⟨b,hb,lo,?_⟩
  by_cases one : b = 1
  · rw [one,one_pow,one_mul]; omega
  have h : (b-1)^6*k^3 < 512*n := Nat.lt_of_not_ge (Nat.find_min ex (show b-1 < b by omega))
  calc
    _ ≤ (2*(b-1))^6*k^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 64*((b-1)^6*k^3) := by ring
    _ ≤ _ := by omega

def internalK (a : ℕ) := 81*4^a
def internalFactor (D : ℕ) := 256*112*D

theorem internal_size (hk : 0 < k) (hi : k^3 ≤ 8*E) :
    (1+2*(4+k^2)*k)*(4^a*n) ≤ internalK a * E * n := by
  have lk := Nat.le_self_pow (by decide : 3 ≠ 0) k
  have h : 1+2*(4+k^2)*k ≤ 81*E := by nlinarith
  apply (Nat.mul_le_mul_right _ h).trans
  unfold internalK
  exact le_of_eq (by ring)

theorem internal_error (lo : E ≤ k^3) (size : b^6*k^3 ≤ 32768*n) :
    (2*radiusCost b D+12*radiusCost b D)^2 * E ≤ (internalFactor D)^2*n := by
  have h := (Nat.mul_le_mul_left (b^6) lo).trans size
  calc
    _ = (112*D)^2*(b^6*E) := by unfold radiusCost; ring
    _ ≤ (112*D)^2*(65536*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold internalFactor; ring

/-- An internal spanner with arbitrarily small polynomial slack. This is
sufficient for the target theorems. It does not claim the polylogarithmic
factor of the cited Theorem 15. -/
theorem internal_proved (ha : 0 < a) (he : 0 < E)
    (dil : ∀ d : ℕ, d^a ≤ N → d ≤ D) :
    Internal.{u} N (internalK a) (internalFactor D) E := by
  intro W inst G size
  let n := Fintype.card W
  by_cases dense : n ≤ E
  · refine ⟨G,0,⟨le_rfl,by simp⟩,(edge_limit G).trans ?_,by simp⟩
    rw [sq]
    apply Nat.mul_le_mul_right
    exact dense.trans (Nat.le_mul_of_pos_left _ (by unfold internalK; positivity))
  have hn : 0 < n := by omega
  obtain ⟨k,hk,lo,hi⟩ := cube_up he
  obtain ⟨b,hb,balance,scale⟩ := first_scale hk hn (by omega)
  have bd : Budget.{u} (4+k^2) k b := budget_cube b k hk
  obtain ⟨H,⟨I⟩⟩ := lemma_sixteen (Z := b^2*k) G ha (by ring_nf; exact le_rfl)
    (fun d hd => dil d (hd.trans size)) hb (toBatch hb bd)
    (coarse_internal (by omega) hk)
  obtain ⟨J,span,cost⟩ := finish I (firstLast I hb hk balance) hb (toBatch hb bd)
  exact ⟨J,_,span,cost.trans (internal_size hk hi),internal_error lo scale⟩

end Better.Balls
