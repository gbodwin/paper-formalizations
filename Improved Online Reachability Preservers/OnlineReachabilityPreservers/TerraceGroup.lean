import OnlineReachabilityPreservers.TerraceColor

/-! Combine the exact estimate for short paths with a discounted path
charge for the longer groups. The lower length requirement is on a sum. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {n p M q k a v K S : ℕ}

theorem bill (hn : 0 < n) (hp : 0 < p)
    (gain : 48*M*p*v + 39*M*n*a + 16*n*p*S < 152*n*p*K) :
    fee M n*v + 13/16*(fee M p*a) + S/12 < 19*(K:ℝ)/24 := by
  have h : 48*(M:ℝ)*p*v + 39*M*n*a + 16*n*p*S < 152*n*p*K := by exact_mod_cast gain
  unfold fee
  field_simp
  linarith only [h]

theorem many (hp : 0 < p) (long : 8*p < M) (more : 1 < q)
    (lower : a*(q-1)*(4*M/p) ≤ K) (up : K ≤ M) :
    a*q ≤ p ∧ fee M p*(a*q : ℕ) ≤ 13/16*(fee M p*a) + 19*(K:ℝ)/240 := by
  let L := 4*M/p
  have scale : 2*M ≤ p*L := by
    have := four_average_width_product (M := M) hp
    rw [mul_comm p L]
    unfold L
    omega
  have pos : 0 < L := (four_average_width hp (M := M) (by omega)).1
  have qt : q ≤ 2*(q-1) := by omega
  have c : a*q ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ a*(2*(q-1))*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a qt)
      _ = 2*(a*(q-1)*L) := by ring
      _ ≤ p*L := (Nat.mul_le_mul_left _ (lower.trans up)).trans scale
  refine ⟨c,?_⟩
  have fine : 15*(fee M p*a)*((q-1:ℕ):ℝ) ≤ K := by
    have h := mul_le_mul_of_nonneg_left (price hp long)
      (show 0 ≤ (a:ℝ)*((q-1:ℕ):ℝ) by positivity)
    have b : (a:ℝ)*((q-1:ℕ):ℝ)*((4*M/p:ℕ):ℝ) ≤ K := by exact_mod_cast lower
    exact le_trans (by apply le_of_eq; ring) (h.trans b)
  have nonneg : 0 ≤ fee M p*a := by unfold fee; positivity
  have sub : ((q-1:ℕ):ℝ) = (q:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have big := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ q by exact_mod_cast more) nonneg
  rw [sub] at fine
  rw [Nat.cast_mul]
  linarith only [fine,big]

theorem group {I : Type*} [LinearOrder I] [Fintype I] (rows : I → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n < M) (long : 8*p < M)
    (cnt : Fintype.card I ≤ p) (le : (∑ i, (rows i).length) ≤ S) (upper : S ≤ M)
    (pos : 0 < q) (low : Fintype.card I*(q-1)*(4*M/p) ≤ S)
    (cap : ∀ i, (rows i).length ≤ q*(4*M/p))
    (gain : 48*M*p*(activeListVertices rows).card + 39*M*n*Fintype.card I + 16*n*p*S <
      152*n*p*∑ i, (rows i).length) : Result n p k M := by
  have h := bill hn hp gain
  have base : ((∑ i, (rows i).length : ℕ):ℝ) ≤ S := by exact_mod_cast le
  rcases eq_or_lt_of_le (show 1 ≤ q from pos) with one|more
  · subst q
    simp only [one_mul] at cap
    apply support rows ss free hn hp dense (by omega) cnt cap (le.trans upper)
    have f : 0 ≤ fee M n*(activeListVertices rows).card := by unfold fee; positivity
    linarith only [h,base,f,Nat.cast_nonneg (α := ℝ) (∑ i, (rows i).length)]
  obtain ⟨room,charge⟩ := many hp long more low upper
  apply colored rows ss free hn hp dense long pos room cap (le.trans upper)
  linarith only [h,charge,base,Nat.cast_nonneg (α := ℝ) (∑ i, (rows i).length)]

end OnlineReachabilityPreservers.Terrace
