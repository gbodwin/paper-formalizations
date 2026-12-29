import PolynomialVFT.Theorem51

namespace PolynomialVFT
/-- Repeated quotient plus Horner evaluation. Each non-base step does
a division, two remainders, a multiplication and an addition. -/
def horner (p a : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | d+1, x =>
    let z := horner p a d (x / p)
    ((x%p + z.1*a)%p,z.2+5)

/-- Executable indexed family on numeric input labels. Keys consist of the
two evaluation points and the affine multiplier and shift. -/
def evaluateKey (p r q L d a b c e x : ℕ) : ℕ × ℕ :=
  let m := horner p a L (x/q)
  let y := horner r b d m.1
  (((c*y.1+e)%r+x%q)%q, m.2+y.2+7)

theorem horner_ops (p a d x : ℕ) : (horner p a d x).2 = 5*d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [horner,ih,Nat.mul_add]

theorem horner_lt {p : ℕ} (hp : 0 < p) (a d x : ℕ) : (horner p a d x).1 < p := by
  cases d with
  | zero => exact hp
  | succ d => exact Nat.mod_lt _ hp

/-- Independent size bound on the unreduced multiply-add intermediate. -/
theorem intermediate {p a : ℕ} (hp : 0 < p) (ha : a < p) (d x : ℕ) :
    x%p + (horner p a d (x/p)).1 * a < p^2+p := by
  have ht := Nat.mul_le_mul (horner_lt hp a d (x/p)).le ha.le
  nlinarith only [Nat.mod_lt x hp,ht]

theorem eval_ops (p r q L d a b c e x : ℕ) :
    (evaluateKey p r q L d a b c e x).2 = 5*L + 5*d + 7 := by
  simp [evaluateKey,horner_ops]

end PolynomialVFT

noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

open Polynomial
variable {p r q : ℕ} [Fact p.Prime] [Fact r.Prime] [NeZero q]

theorem horner_eval (a : ZMod p) (d x : ℕ) :
    ((horner p a.val d x).1 : ZMod p) = (message (digits p d x)).eval a := by
  induction d generalizing x with
  | zero => simp [message,horner]
  | succ d ih =>
    rw [horner]
    dsimp only
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,
      ZMod.natCast_zmod_val,ih]
    simp only [message,eval_finsetSum,eval_monomial]
    rw [Fin.sum_univ_succ]
    simp [digits,pow_succ,Finset.sum_mul,mul_assoc]

theorem horner_val (a : ZMod p) (d x : ℕ) :
    (horner p a.val d x).1 = ((message (digits p d x)).eval a).val := by
  rw [← horner_eval,ZMod.val_natCast_of_lt (horner_lt (NeZero.pos p) _ _ _)]

theorem affine_val (c y e : ZMod r) :
    (c.val*y.val+e.val)%r = (c*y+e).val := by
  rw [ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod]

variable [Fintype V]
omit [DecidableEq V] in
theorem realize (rank : V ≃ Fin (Fintype.card V)) {L d : ℕ}
    (hg : Fintype.card V/q+1 ≤ p^L) (ht : p ≤ r^d) (j : Keys p r) (v : V) :
    (evaluateKey p r q L d j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val (rank v).val).1 =
      (deltaHash (q := q) rank (residueCode (NeZero.pos r) ht)
        (digitCode (NeZero.pos p) hg) j v).val := by
  simp only [evaluateKey]
  rw [horner_val,horner_val,affine_val]
  let z := (j.2.2.1*(message (digits r d ((message (digits p L ((rank v).val/q))).eval j.1).val)).eval j.2.1 + j.2.2.2).val
  change (z+(rank v).val%q)%q = ((z : ZMod q)+((rank v).val : ZMod q)).val
  rw [ZMod.val_add,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_add_mod]

omit [DecidableEq V] in
theorem length_bound (p r q a b c e x : ℕ) :
    (evaluateKey p r q (depth V) (stages (depth V)) a b c e x).2 ≤
      10*depth V+17 := by
  rw [eval_ops]
  unfold stages
  have hh := Nat.log_le_self 2 (depth V)
  omega
end PolynomialVFT
