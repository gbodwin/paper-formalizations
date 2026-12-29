import PathDiscrepancy.PointLines

/-! Specialization to a square of side m⁶, with n=m¹². The numerical
prime input is the usual interval supplied by Bertrand's postulate. -/
namespace PathDiscrepancy.Residue
open Finset
variable {V I : Type*} [DecidableEq V]

theorem step_lt {m d L p C : ℕ} (large : C < m) (lo : m^3 ≤ p)
    (len : m^4 ≤ C*(L-1)) (span : d*(L-1) < m^6) : d < p := by
  by_contra! bad
  have a : m^3 ≤ d := lo.trans bad
  have pos : 0 < m := by omega
  have b : m^3 ≤ L-1 := Nat.le_of_mul_le_mul_left (by
    rw [← pow_succ']
    exact len.trans (Nat.mul_le_mul_right _ large.le)) pos
  have q := Nat.mul_le_mul a b
  rw [← pow_add] at q
  exact span.not_ge q

theorem square (P : Finset I) (U : Finset V) (row : I → Finset V)
    (proj : V → ℕ) (pt : I → ℕ → V) (a d L : I → ℕ) (h m C : ℕ)
    (large : C < m) (prime : Nat.Prime (2*h+1))
    (lo : m^3 ≤ 2*h+1) (hi : 2*h+1 ≤ 2*m^3)
    (sub : ∀ i ∈ P, row i ⊆ U)
    (span : ∀ i ∈ P, row i = (range (L i)).image (pt i))
    (ap : ∀ i ∈ P, ∀ j < L i, proj (pt i j) = a i + d i * j)
    (width : ∀ i ∈ P, 0 < d i ∧ d i * (L i-1) < m^6)
    (lengths : ∀ i ∈ P, m^4 ≤ C*(L i-1) ∧ L i ≤ C*m^4) :
    ∃ color : V → Bool, RMS.squares P row U color ≤ P.card * (((C+1)^2+1)*m^3) := by
  have pos : 0 < m := by omega
  have step : ∀ i ∈ P, 0 < d i ∧ d i < 2*h+1 :=
    fun i hi => ⟨(width i hi).1,step_lt large lo (lengths i hi).1 (width i hi).2⟩
  have bound : ∀ i ∈ P, L i / (2*h+1) ≤ C*m := by
    intro i mem
    apply Nat.le_of_mul_le_mul_left _ prime.pos
    calc
      _ ≤ L i := Nat.mul_div_le _ _
      _ ≤ C*m^4 := (lengths i mem).2
      _ = m^3*(C*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ lo
  obtain ⟨c,ok⟩ := point_lines P U row proj pt a d L h (C*m) prime sub span ap step bound
  refine ⟨c,ok.trans (Nat.mul_le_mul_left _ ?_)⟩
  have b : C*m+1 ≤ (C+1)*m := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ ((C+1)*m)^2 + m^3 := Nat.add_le_add (Nat.pow_le_pow_left b 2) (by omega)
    _ = (C+1)^2 * m^2 + m^3 := by rw [mul_pow]
    _ ≤ _ := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))) _

end PathDiscrepancy.Residue
