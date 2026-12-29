import IdMachine
import LightEFTSpanners.CorrectedPolynomialSeed

/-! Padded RAM charges for record scans, projection, filtering, sorting,
matrix materialization and bit arithmetic. The seed and packing producers
return their own charges. The binary threshold tests return theirs too. -/
namespace LightEFTSpanners.NativeWeighted.Layers.Meter
open Raw Raw.Binary CorrectedRuntime Polynomial
structure Dim where
  n : ℕ
  m : ℕ
  b : ℕ
  q : ℕ
  active : q < m

def input (n m b q : ℕ) := n+m+b+digits q+1
def bits (d : Dim) := input d.n d.m d.b d.q
def lifted (d : Dim) := d.n*(d.m+2*d.q+1)
def frontSize (d : Dim) :=
  let N := lifted d
  N+N*N+(d.b+(N*N+1)+d.q+digits 1+rationalBits 1+rationalBits 0+1)+1
def tests (d : Dim) :=
  (d.q+1)*(d.m*((distanceBudget d.n+1)*arithmeticFee (width d.n d.b)))
def scans (d : Dim) :=
  let z := frontSize d + bits d + 16
  let catalogs := 64*z^3
  let ordering := 64*z^3
  let projection := 64*z^3
  let passes := (d.q+1)*(d.m+1)*(64*z^4)
  (catalogs+ordering+projection+passes)*arithmeticFee (16*z^2)
def initial (n m b q : ℕ) := 64*(input n m b q+1)^3

private theorem vn : BoundedByPoly bits Dim.n :=
  .base (fun d => by unfold bits input;omega)
private theorem em : BoundedByPoly bits Dim.m :=
  .base (fun d => by unfold bits input;omega)
private theorem bb : BoundedByPoly bits Dim.b :=
  .base (fun d => by unfold bits input;omega)
private theorem qq : BoundedByPoly bits Dim.q :=
  .base (fun d => by have := d.active;unfold bits input;omega)

theorem front_poly : BoundedByPoly bits frontSize := by
  unfold frontSize lifted
  dsimp only
  with_reducible
    repeat' first | exact vn | exact em | exact qq | exact bb |
      apply BoundedByPoly.const | apply BoundedByPoly.add | apply BoundedByPoly.mul

set_option maxHeartbeats 1200000 in
theorem extra_poly : BoundedByPoly bits (fun d => scans d + tests d) := by
  have hx : BoundedByPoly bits bits := .base fun _ => le_rfl
  unfold scans tests arithmeticFee heavy move scratch width space distanceWidth distanceBudget
  dsimp only
  with_reducible
    repeat' first | exact hx | exact front_poly | exact vn | exact em | exact qq | exact bb |
      apply BoundedByPoly.const | apply BoundedByPoly.add | apply BoundedByPoly.mul |
      apply BoundedByPoly.pow | apply BoundedByPoly.log2

theorem monotone_eval (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add];exact Nat.add_le_add hp hq
  | monomial n x =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem bound (P : Polynomial ℕ) :
    ∃ R : Polynomial ℕ, ∀ d, P.eval (frontSize d) + (scans d + tests d) ≤ R.eval (bits d) := by
  obtain ⟨p,hp⟩ := front_poly
  obtain ⟨r,hr⟩ := extra_poly
  refine ⟨P.comp p + r,fun d => ?_⟩
  rw [eval_add,eval_comp]
  exact Nat.add_le_add (monotone_eval P (hp d)) (hr d)
end LightEFTSpanners.NativeWeighted.Layers.Meter
