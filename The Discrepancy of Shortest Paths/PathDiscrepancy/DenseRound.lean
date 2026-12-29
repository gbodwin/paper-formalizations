import PathDiscrepancy.SparseRound

namespace PathDiscrepancy.Entropy
open Finset Packing Ordered
universe u
variable {V : Type u} [DecidableEq V] {P : Finset (List V)} {U : Finset V}
variable {B r k : ℕ}

omit [DecidableEq V] in
theorem dense_price {j : ℕ} (large : 24*B ≤ 256^r) (size : U.card ≤ 256^k) (stage : j ≤ k)
    (A : Finset (Sym2 V)) (big : 256^(k+j) < A.card) :
    6*B*(volume U A)^2 ≤ A.card * 256^(k-j+r) := by
  calc
    _ ≤ 256^r * (256^k)^2 := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left ((min_le_left _ _).trans size) _)
    _ = 256^(k+j) * 256^(k-j+r) := by
      rw [← pow_mul,← pow_add,← pow_add,show r+k*2 = k+j+(k-j+r) by omega]
    _ ≤ _ := Nat.mul_le_mul_right _ big.le

theorem dense_cost {j : ℕ} (stage : j+1 ≤ k) :
    2550*(14*4^(k-j+r)) + (2*factor r*4^k - factor r*4^(k-j)) ≤
      2*factor r*4^k - factor r*4^(k-(j+1)) := by
  have top : factor r*4^(k-j) ≤ 2*factor r*4^k :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have pay : 2550*(14*4^(k-j+r)) + factor r*4^(k-(j+1)) ≤ factor r*4^(k-j) := by
    unfold factor
    rw [pow_add 4 (k-j) r,show k-j = (k-(j+1))+1 by omega,pow_succ 4 (k-(j+1))]
    nlinarith [Nat.zero_le (4^(k-(j+1))*4^r)]
  omega

theorem big_rows (ext : Rule.{u} B) (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (large : 24*B ≤ 256^r) (size : U.card ≤ 256^k) (j : ℕ) (stage : j ≤ k) :
    ∀ A : Finset (Sym2 V), A.card ≤ 256^(k+j) →
      colorable P Edges.row A (2*factor r*4^k - factor r*4^(k-j)) := by
  induction j with
  | zero =>
    intro A lim
    apply raise (small_rows ext sub nd comp large k A lim)
    rw [Nat.sub_zero,mul_assoc]
    omega
  | succ j ih =>
    intro A lim
    rw [← add_assoc,pow_succ'] at lim
    have step (Y : Finset (Sym2 V)) (big : 256^(k+j) < Y.card)
        (_ : Y.card ≤ 256*256^(k+j)) :=
      color_step ext sub nd comp (dense_price large size (by omega : j ≤ k) Y big)
    exact raise (batch (ih (by omega)) step lim) (dense_cost stage)

end PathDiscrepancy.Entropy
