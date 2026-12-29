import PathDiscrepancy.GridFamily

/-! §6.1 and [14], §§4.2–4.6. Explicit integer parameters on an
unbounded sequence. The citations use a smaller set of candidate rises.
The nearest direction does not change when extending the candidate set. -/
namespace PathDiscrepancy.Grid
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ψ : ℕ → R} {b : R} {L B D : ℕ} {f : ℕ → ℕ}

theorem picks.widen (p : picks ψ b L B f) (hd : B ≤ D) (hb : b ≤ B)
    (shift : ∀ i, i+1 < L → ψ i ≤ ψ (i+1)) : picks ψ b L D f := by
  intro i hi
  refine ⟨(p i hi).1.trans hd,?_⟩
  intro k _
  by_cases le : k ≤ B
  · exact (p i hi).2 k le
  have bk : (B:R) < k := Nat.cast_lt.mpr (by omega)
  have s := shift i hi
  have lt : |(B:R)+(ψ (i+1)-ψ i)-b| < |(k:R)+(ψ (i+1)-ψ i)-b| := by
    rw [abs_of_nonneg (show 0 ≤ (B:R)+(ψ (i+1)-ψ i)-b by linarith),
      abs_of_nonneg (show 0 ≤ (k:R)+(ψ (i+1)-ψ i)-b by linarith)]
    linarith
  have strict := (((p i hi).2 B le_rfl).1.trans_lt lt)
  exact ⟨strict.le,fun e => (strict.ne e).elim⟩

namespace Dyadic
def layers (k : ℕ) := 2^k
def cap (k : ℕ) := 262144*k^2
def height (k : ℕ) := 4*layers k*cap k
def total (k : ℕ) := layers k*height k
def mesh (k : ℕ) := layers k / (4096*k)
def count (k : ℕ) := (cap k - 1)*mesh k + 1
def number (k : ℕ) := (2*layers k*cap k)*count k

variable {k : ℕ}

theorem large (hk : 32 ≤ k) : 4096*k ≤ layers k ∧ k^2 ≤ layers k := by
  unfold layers
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    exact ⟨by omega,by nlinarith [ih.2]⟩

theorem logs (hk : 32 ≤ k) : 2^k ≤ total k ∧ total k ≤ 2^(4*k) := by
  have p : 0 < layers k := Nat.two_pow_pos k
  have q : 0 < cap k := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  refine ⟨Nat.le_mul_of_pos_right (layers k) (Nat.mul_pos (Nat.mul_pos (by decide) p) q),?_⟩
  have a : 1048576 ≤ layers k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ k by omega)
  calc
    _ = 1048576 * k^2 * layers k^2 := by unfold total height cap; ring
    _ ≤ layers k * layers k * layers k^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul a (large hk).2)
    _ = _ := by rw [show 4*k = k*4 by omega,pow_mul]; unfold layers; ring

theorem mesh_bounds (hk : 32 ≤ k) :
    0 < mesh k ∧ 4096*k*mesh k ≤ layers k ∧ layers k ≤ 8192*k*mesh k := by
  have p : 0 < 4096*k := by omega
  have pos : 0 < mesh k := Nat.div_pos (large hk).1 p
  have a : 4096*k*mesh k ≤ layers k := Nat.mul_div_le _ _
  have b : layers k < 4096*k*(mesh k + 1) := by
    exact ((Nat.div_lt_iff_lt_mul p).mp (show layers k / (4096*k) < mesh k + 1 by exact Nat.lt_succ_self _)).trans_eq (Nat.mul_comm _ _)
  rw [Nat.mul_add,mul_one] at b
  have c := Nat.le_mul_of_pos_right (4096*k) pos
  refine ⟨pos,a,?_⟩
  rw [show 8192*k*mesh k = 2*(4096*k*mesh k) by ring]
  omega

theorem plentiful (hk : 32 ≤ k) : total k * (k+1) ≤ number k := by
  have b : 2*(8192*k)*(k+1) ≤ cap k - 1 := by
    unfold cap
    apply Nat.le_sub_of_add_le
    nlinarith
  have c : 2*layers k*(k+1) ≤ count k := by
    calc
      _ ≤ 2*(8192*k*mesh k)*(k+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mesh_bounds hk).2.2)
      _ = 2*(8192*k)*(k+1)*mesh k := by ring
      _ ≤ (cap k-1)*mesh k := Nat.mul_le_mul_right _ b
      _ ≤ _ := Nat.le_succ _
  unfold number
  refine le_trans ?_ (Nat.mul_le_mul_left _ c)
  exact le_of_eq (by unfold total height; ring)

end Dyadic
end PathDiscrepancy.Grid
