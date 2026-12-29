import Generate.Chunks

noncomputable section
namespace PolynomialVFT.Drop
open Module Generate Generate.Field FieldDomain
variable {p r d : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

def project (x : K) : Fin r → ZMod p := fun i => b.equivFun x i.succ

theorem add (u v : K) : project b (u+v) = project b u + project b v := by
  funext i
  simp [project]

theorem zero : project b 0 = 0 := by funext i; simp [project]

def shift (c : ZMod p) := b.equivFun.symm (fun j => if j=0 then c else 0)

theorem kernel (c : ZMod p) : project b (shift b c) = 0 := by
  funext j
  simp [shift,project]

theorem ambiguity {u v : K} (he : project b u = project b v) :
    ∃ c, u = v + shift b c := by
  refine ⟨b.equivFun u 0 - b.equivFun v 0,?_⟩
  apply b.equivFun.injective
  funext j
  cases j using Fin.cases with
  | zero => simp [shift]
  | succ i => simpa [shift,project] using congrFun he i

theorem coord (x : ℕ) :
    b.equivFun (labels b (x : ZMod (p^(r+1)))) = digits p (r+1) (x%(p^(r+1))) := by
  change b.equivFun (b.equivFun.symm (digits p (r+1) (x : ZMod (p^(r+1))).val)) = _
  rw [LinearEquiv.apply_symm_apply,ZMod.val_natCast]

theorem label_zero : labels b 0 = 0 := by
  apply b.equivFun.injective
  have h := coord b 0
  rw [Nat.cast_zero,Nat.zero_mod] at h
  rw [h,map_zero]
  generalize r+1 = k
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    funext i
    cases i using Fin.cases <;> simp [digits,ih]

theorem low (x : ℕ) :
    project b (labels b (↑(p*x) : ZMod (p^(r+1)))) = digits p r (x%(p^r)) := by
  funext j
  unfold project
  rw [coord,pow_succ',Nat.mul_mod_mul_left]
  simp [digits,Nat.mul_div_cancel_left _ (NeZero.pos p)]

def dataAt (d x : ℕ) := code (labels b) d (p*x)
def raw (d : ℕ) (a : K) (x : ℕ) := fieldHash a (dataAt b d x)
def view (d : ℕ) (a : K) (x : ℕ) := project b (raw b d a x)

theorem div_base (x : ℕ) :
    p*x / p^(r+1) = x/p^r := by
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (NeZero.pos p)]

theorem coords (d x : ℕ) :
    project b (dataAt b d x).2 = digits p r (x%(p^r)) := low b x

theorem high (d x : ℕ) :
    (dataAt b d x).1 = labels b ∘ digits (p^(r+1)) d (x/p^r) := by
  simp only [dataAt,code,div_base]

end PolynomialVFT.Drop
