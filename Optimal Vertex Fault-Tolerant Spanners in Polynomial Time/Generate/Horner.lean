import Generate.Tensor
noncomputable section
namespace PolynomialVFT.Generate.Field
open Polynomial Module FieldDomain

variable {p q r : ℕ} [NeZero q] {K : Type} [Field K]

omit [NeZero q] in
theorem split (e : ZMod q ≃ K) (a : K) (d x : ℕ) :
    fieldHash a (code e (d+1) x) = a*fieldHash a (code e d (x/q)) + e (x : ZMod q) := by
  simp only [fieldHash,code,message,eval_finsetSum,eval_monomial,Function.comp_apply]
  rw [Fin.sum_univ_succ]
  simp only [digits,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,pow_zero,mul_one,
    Fin.val_succ,pow_succ,← mul_assoc,← Finset.sum_mul]
  ring

variable [Fact p.Prime] [Algebra (ZMod p) K]
variable (b : Basis (Fin r) (ZMod p) K)

theorem compute_spec (a : K) (d x : ℕ) :
    compute p (p^r) (coeff b) (reprV b a) d x =
      reprV b (fieldHash a (code (labels b) d x)) := by
  induction d generalizing x with
  | zero =>
    rw [compute,packet_spec b]
    simp [fieldHash,code,message]
  | succ d ih =>
    rw [compute,ih,packet_spec b x,step_spec,split]

theorem one_chunk (K : Type) [Field K] :
    ¬Function.Injective (fun a : K => fun x : (Fin 0 → K) × K => fieldHash a x) := by
  intro h
  apply zero_ne_one (h _)
  funext x
  simp [fieldHash,message]

end PolynomialVFT.Generate.Field
