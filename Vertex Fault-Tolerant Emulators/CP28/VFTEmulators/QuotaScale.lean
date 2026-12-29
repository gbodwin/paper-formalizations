import VFTEmulators.QuotaDebits
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V

def price (k A : ℕ) := 128*k^2*(k+1)*(32*k*A)^3
def threshold (k L : ℕ) := 16384*k^2*L
def quotaBase (k L f : ℕ) :=
  (price k (Inter.scale k (8*L) L) + (2*threshold k L)^3)*f

theorem factor {A : ℕ} (pk : 0 < k) (pa : 0 < A) (pj : 0 < j)
    (bound : price k A * f ≤ τ) :
    128*k^2*(k+1)*A^(j+1)*(32*k)^j*f^((j+1)/2) ≤ τ^((j+1)/2) := by
  let h := (j+1)/2
  have a : 1 ≤ h := by unfold h;omega
  have z : j+1 ≤ 3*h := by unfold h;omega
  have p : 0 < 32*k := by positivity
  have q : 0 < 128*k^2*(k+1) := by positivity
  apply le_trans _ (Nat.pow_le_pow_left bound h)
  rw [mul_pow (price k A) f]
  apply Nat.mul_le_mul_right
  rw [price,mul_pow _ _ h,← pow_mul,mul_pow (32*k)]
  have r := Nat.pow_le_pow_right q a
  rw [pow_one] at r
  rw [mul_assoc (128*k^2*(k+1)),mul_comm (A^(j+1))]
  exact Nat.mul_le_mul r (Nat.mul_le_mul
    (Nat.pow_le_pow_right p (by omega)) (Nat.pow_le_pow_right pa z))

theorem amortize {M A C T : ℕ} (pk : 0 < k) (pa : 0 < A) (pj : 0 < j)
    (bound : price k A * f ≤ τ)
    (sat : C * τ^((j+1)/2) ≤ 2*M*(32*k*d)^j)
    (thin : T ≤ C*((k+1)*(2*(A^(j+1)*f^((j+1)/2))))) :
    32*k^2*T ≤ M*d^j := by
  calc
    _ ≤ 32*k^2*(C*((k+1)*(2*(A^(j+1)*f^((j+1)/2))))) := Nat.mul_le_mul_left _ thin
    _ ≤ C*τ^((j+1)/2) / (2*(32*k)^j) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      apply le_trans _ (Nat.mul_le_mul_left C (factor pk pa pj bound))
      exact le_of_eq (by ring)
    _ ≤ M*d^j := by
      apply Nat.div_le_of_le_mul
      exact sat.trans_eq (by ring)
theorem tiny {M : ℕ} (pk : 0 < k) (pl : 0 < L) (pj : 0 < j) (hf : 0 < f)
    (bound : quotaBase k L f ≤ τ) (sm : M < threshold k L) (width : b ≤ 2*M) :
    2*M*b^j < τ^((j+1)/2) := by
  have t : 0 < 2*threshold k L := by unfold threshold;positivity
  have q : (2*threshold k L)^3 ≤ τ := by
    apply le_trans _ bound
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ hf)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width j))
  rw [← pow_succ']
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left (show 2*M < 2*threshold k L by omega)
    (show j+1 ≠ 0 by omega))
  apply le_trans _ (Nat.pow_le_pow_left q ((j+1)/2))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right t (by omega)

end
end VFTEmulators.Aggregate
