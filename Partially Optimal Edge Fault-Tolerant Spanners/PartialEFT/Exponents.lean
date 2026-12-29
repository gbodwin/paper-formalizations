import PartialEFT.Costed
namespace PartialEFT.Graph
open scoped ENNReal
variable {n m k f : ℕ}

/-- Same two parity cases as v1, raised to 2k so no rounding of roots
or hidden dependence on k is needed. -/
def Printed (n m k f c : ℕ) :=
  m ≤ 32*k*n*f*c ∨
    m^(2*k) ≤ (2304*k^4*c)^k * n^(2*k+2) * f^(k-k%2)

theorem printed {c b : ℕ} (hc : 0 < c) (le : b ≤ c*f) (h : Size n m k b) :
    Printed n m k f c := by
  rcases h with a|a
  · left
    exact a.trans ((Nat.mul_le_mul_left _ le).trans (le_of_eq (by ring)))
  right
  have e : k-k%2 = k/2*2 := by omega
  have z : c^(k-k%2) ≤ c^k := Nat.pow_le_pow_right hc (by omega)
  calc
    m^(2*k) = (m^k)^2 := by rw [← pow_mul,mul_comm]
    _ ≤ ((48*k^2)^k*n^(k+1)*b^(k/2))^2 := Nat.pow_le_pow_left a _
    _ = (2304*k^4)^k*n^(2*k+2)*b^(k-k%2) := by
      rw [e,show 2304*k^4 = (48*k^2)^2 by ring,← pow_mul,show 2*k=k*2 by ring, pow_mul (48*k^2) k 2]
      simp only [mul_pow]
      ring
    _ ≤ (2304*k^4)^k*n^(2*k+2)*(c*f)^(k-k%2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ ≤ (2304*k^4)^k*n^(2*k+2)*(c^k*f^(k-k%2)) := by
      rw [mul_pow c f]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)
    _ = _ := by rw [mul_pow _ c]; ring

theorem printed₁ (h : Size n m k f) :
    m ≤ 32*k*n*f ∨ m^(2*k) ≤ (2304*k^4)^k * n^(2*k+2) * f^(k-k%2) := by
  simpa [Printed] using printed (f := f) (c := 1) (by decide) (by simp) h

theorem printed₂ (hk : 0 < k) (h : Size n m k ((2*k-1)*f)) :
    m ≤ 64*k^2*n*f ∨ m^(2*k) ≤ (4608*k^5)^k * n^(2*k+2) * f^(k-k%2) := by
  have a := printed (f := f) (c := 2*k) (by omega)
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) h
  unfold Printed at a
  rwa [show 32*k*n*f*(2*k) = 64*k^2*n*f by ring,
    show 2304*k^4*(2*k) = 4608*k^5 by ring] at a

variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder V]

theorem both (G : Graph V E) (w : E → ℝ≥0∞) (A : List V) (L : List E)
    (all : A.toFinset = Finset.univ) (hn : 0 < Fintype.card V)
    (hk : 0 < k) (hf : 0 < f) :
    letI := weightOrder w
    let n := Fintype.card V
    let H := greedy (G.test₁ w f (2*k-1)) L.toFinset
    let z := Meter.execute G A L k f
    G.EFT w L.toFinset H f (2*k-1) ∧
      (H.card ≤ 32*k*n*f ∨
        H.card^(2*k) ≤ (2304*k^4)^k*n^(2*k+2)*f^(k-k%2)) ∧
    G.EFT w L.toFinset z.1.toFinset f (2*k-1) ∧
      (z.1.length ≤ 64*k^2*n*f ∨
        z.1.length^(2*k) ≤ (4608*k^5)^k*n^(2*k+2)*f^(k-k%2)) ∧
    z.1.Nodup ∧ z.2 ≤ 64*(A.length+L.length+1)^6 := by
  let _ := weightOrder w
  obtain ⟨a,b⟩ := G.theorem14 (sorted w) hn hk hf L.toFinset
  obtain ⟨d,e,g,j⟩ := Meter.costed_all G w A L all hn hk hf
  exact ⟨a,printed₁ b,d,printed₂ hk e,g,j⟩

end PartialEFT.Graph
