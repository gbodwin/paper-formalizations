import PathDiscrepancy.OneRound
import PathDiscrepancy.Batch

namespace PathDiscrepancy.Entropy
open Finset Packing Ordered
universe u
variable {V : Type u} [DecidableEq V] {P : Finset (List V)} {U : Finset V}
variable {B r : ℕ}

def factor (r : ℕ) := 100000*4^r

omit [DecidableEq V] in
theorem sparse_price (U : Finset V) (A : Finset (Sym2 V)) {k : ℕ}
    (large : 24*B ≤ 256^r) (size : A.card ≤ 256^k) :
    6*B*(volume U A)^2 ≤ A.card * 256^(k+r) := by
  calc
    _ ≤ 6*B*(2*A.card)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_right _ _) _)
    _ = A.card * (A.card * (24*B)) := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul size large)

theorem small_rows (ext : Rule.{u} B) (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (large : 24*B ≤ 256^r) (k : ℕ) :
    ∀ A : Finset (Sym2 V), A.card ≤ 256^k → colorable P Edges.row A (factor r*4^k) := by
  induction k with
  | zero =>
    intro A size
    refine ⟨fun _ => true,fun p _ => ?_⟩
    have h := unit (Edges.row p) A (fun _ => true)
    rw [linearAnswer_eq,inter_comm,← linearAnswer_eq] at h
    have pos : 0 < 4^r := Nat.pow_pos (by decide)
    apply h.trans
    unfold factor
    simp only [pow_zero,mul_one] at size ⊢
    omega
  | succ k ih =>
    intro A size
    rw [pow_succ'] at size
    have step (Y : Finset (Sym2 V)) (_ : 256^k < Y.card) (lim : Y.card ≤ 256*256^k) :=
      color_step ext sub nd comp (sparse_price U Y large
        (show Y.card ≤ 256^(k+1) by rwa [pow_succ']))
    apply raise (batch ih step size)
    unfold factor
    rw [pow_add 4 (k+1) r,pow_succ 4 k]
    nlinarith [Nat.zero_le (4^k*4^r)]

end PathDiscrepancy.Entropy
