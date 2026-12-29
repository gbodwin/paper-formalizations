import Generate.Packets

namespace PolynomialVFT.Generate.Field
open Finset Module

abbrev Tensor (r : ℕ) := Vector (Vector (Vector ℕ r) r) r
variable {p r : ℕ}

/-- Coordinate k is the sum of the low digit and the bilinear product
with the previous accumulator, using the r³ coefficients of the field. -/
def step (p : ℕ) (T : Tensor r) (a b c : Vector ℕ r) : Vector ℕ r :=
  Vector.ofFn fun k : Fin r =>
    (c[k.val] + ∑ i : Fin r, ∑ j : Fin r, a[i.val]*b[j.val]*T[i.val][j.val][k.val]) % p

def compute (p q : ℕ) (T : Tensor r) (a : Vector ℕ r) : ℕ → ℕ → Vector ℕ r
  | 0,x => packet p r (x%q)
  | d+1,x =>
    let b := compute p q T a d (x/q)
    step p T a b (packet p r (x%q))

noncomputable section
variable [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin r) (ZMod p) K)

def reprV (x : K) : Vector ℕ r := Vector.ofFn (fun i : Fin r => (b.equivFun x i).val)
def coeff : Tensor r := Vector.ofFn fun i : Fin r =>
  Vector.ofFn fun j : Fin r => reprV b (b i * b j)

theorem repr_inj : Function.Injective (reprV b) := by
  intro x y he
  apply b.equivFun.injective
  funext i
  apply ZMod.val_injective _
  simpa [reprV] using congrArg (fun v : Vector ℕ r => v[i.val]) he

theorem bounded (i j k : Fin r) : (coeff b)[i.val][j.val][k.val] < p := by
  simp only [coeff,reprV,Vector.getElem_ofFn]
  exact ZMod.val_lt _

theorem bilinear (x y : K) (k : Fin r) :
    b.equivFun (x*y) k =
    ∑ i : Fin r, ∑ j : Fin r, b.equivFun x i * b.equivFun y j * b.equivFun (b i*b j) k := by
  have hx := b.sum_equivFun x
  have hy := b.sum_equivFun y
  conv => lhs; rw [← hx,← hy]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem step_spec (x y z : K) :
    step p (coeff b) (reprV b x) (reprV b y) (reprV b z) = reprV b (x*y+z) := by
  apply Vector.ext
  intro k hk
  simp only [step,coeff,reprV,Vector.getElem_ofFn]
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,map_add,
    Pi.add_apply]
  rw [bilinear b x y,add_comm]

def labels : ZMod (p^r) ≃ K :=
  ((serial (p^r)).trans (Separate.number p r)).trans b.equivFun.symm.toEquiv

theorem packet_spec (x : ℕ) :
    packet p r (x%(p^r)) = reprV b (labels b (x : ZMod (p^r))) := by
  have hl : b.equivFun (labels b (x : ZMod (p^r))) = digits p r (x%(p^r)) := by
    change b.equivFun (b.equivFun.symm (digits p r (x : ZMod (p^r)).val)) = _
    rw [LinearEquiv.apply_symm_apply,ZMod.val_natCast]
  simp only [packet,dig_spec,reprV,hl]

end
end PolynomialVFT.Generate.Field
