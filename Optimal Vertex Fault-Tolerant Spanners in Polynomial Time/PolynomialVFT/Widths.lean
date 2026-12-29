import PolynomialVFT.Instantiate
namespace PolynomialVFT

/-- Bit length certificate for the data arithmetic of horner, including
each unreduced multiply-add and recursive quotient. -/
def fits (M p a : ℕ) : ℕ → ℕ → Prop
  | 0, x => x < M
  | d+1, x =>
    x < M ∧ x%p + (horner p a d (x/p)).1*a < M ∧ fits M p a d (x/p)

theorem horner_width {p a M : ℕ} (ha : a < p) (hm : p^2+p ≤ M)
    (d x : ℕ) (hx : x < M) : fits M p a d x := by
  induction d generalizing x with
  | zero => exact hx
  | succ d ih =>
    exact ⟨hx,(intermediate (by omega) ha d x).trans_le hm,
      ih _ ((Nat.div_le_self x _).trans_lt hx)⟩

def evalFits (M p r q L d a b c e x : ℕ) : Prop :=
  let z := (horner p a L (x/q)).1
  let y := (horner r b d z).1
  x < M ∧ q < M ∧ p < M ∧ r < M ∧
  fits M p a L (x/q) ∧ fits M r b d z ∧ c*y+e < M ∧ (c*y+e)%r+x%q < M

theorem width_eval {p r q a b c e x W : ℕ} (ha : a < p) (hb : b < r)
    (hc : c < r) (he : e < r) (hq : 0 < q) (hp : p < 2^W) (hr : r < 2^W)
    (hu : q < 2^W) (hx : x < 2^W) (L d : ℕ) :
    evalFits (2^(2*W+1)) p r q L d a b c e x := by
  let M := 2^(2*W+1)
  have hM : M = (2^W)^2 * 2 := by unfold M; rw [pow_succ,mul_comm 2 W,pow_mul]
  have hs : 2^W < M := by rw [hM]; nlinarith
  have huge (z) (hz : z < 2^W) : z^2+z ≤ M := by rw [hM]; nlinarith
  have hpos : 0 < r := by omega
  let z := (horner p a L (x/q)).1
  let y := (horner r b d z).1
  have hy : y < r := horner_lt hpos _ _ _
  refine ⟨hx.trans hs,hu.trans hs,hp.trans hs,hr.trans hs,
    horner_width ha (huge _ hp) _ _ ((Nat.div_le_self _ _).trans_lt (hx.trans hs)),
    horner_width hb (huge _ hr) _ _ ((horner_lt (by omega) _ _ _).trans (hp.trans hs)),?_,?_⟩
  · change c*y+e < M
    nlinarith only [Nat.mul_le_mul hc.le hy.le,he,huge _ hr]
  · change (c*y+e)%r + x%q < M
    rw [hM]
    nlinarith only [Nat.mod_lt (c*y+e) hpos,Nat.mod_lt x hq,hu,hr,
      show 2^W ≤ (2^W)^2 by nlinarith]
end PolynomialVFT
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V]

omit [DecidableEq V] in
theorem width_for_eight {p r q B : ℕ} (hq : q ≤ 8*Fintype.card V)
    (hp : p ≤ 8*q*B*depth V) (hr : r ≤ 16*q*B*stages (depth V)) :
    p < 2^(keyWidth V B+3) ∧ r < 2^(keyWidth V B+3) ∧
    q < 2^(keyWidth V B+3) ∧ Fintype.card V < 2^(keyWidth V B+3) := by
  obtain ⟨h1,h2⟩ := key_width (V := V) (q := Fintype.card V) le_rfl
    (le_refl (8*Fintype.card V*B*depth V)) (le_refl (16*Fintype.card V*B*stages (depth V)))
  have hn : Fintype.card V < 2^keyWidth V B := by
    apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    apply Nat.pow_le_pow_right (by decide)
    unfold keyWidth depth
    omega
  rw [pow_add]
  norm_num
  exact ⟨by nlinarith only [hp,h1,Nat.mul_le_mul_right (B*depth V) hq],
    by nlinarith only [hr,h2,Nat.mul_le_mul_right (B*stages (depth V)) hq],
    by omega,by omega⟩
end PolynomialVFT
