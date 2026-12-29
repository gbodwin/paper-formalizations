import PartStop
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Count
open GraphRegularity.Gate.Depth.Unary
def final : Depth.Unary.State → Bool
  | .skip _ 4 => true
  | _ => false
def past : Depth.Unary.State → Bool
  | .skip _ j => decide (j < 4)
  | .group .. | .done .. => true
  | _ => false
theorem closed (a b : Depth.Unary.State) (e : Depth.Unary.step a = some b) (h : (past a || final a) = true) :
    past b = true := by
  cases a <;> simp only [past,final,Bool.false_or,Bool.true_or,Bool.false_eq_true] at h e
  case skip v j =>
    have l : j ≤ 4 := by
      by_contra! z
      have t : final (.skip v j)=false := by unfold final;split <;> simp_all
      change (decide (j<4) || final (.skip v j)) = true at h
      simp [t,not_lt.mpr z.le] at h
    cases v with
    | zero => simp [Depth.Unary.step] at e;subst b;rfl
    | succ v =>
      cases j <;> simp [Depth.Unary.step] at e <;> subst b <;> simp [past];omega
  case group v j t =>
    cases v <;> cases j <;> simp [Depth.Unary.step] at e <;> subst b <;> rfl
  case done => simp [Depth.Unary.step] at e
def cost (n w : ℕ) := w*(2*n+1+1)+(2*n+1+1)
theorem clipped {w k : ℕ} (n : ℕ) (h : k < 2^w) :
    Within (stop Depth.Unary.step final) (cost n w) (.go (Gate.bits w k).reverse 0 (2*n))
      (.skip (min k (2*n)) 4) := by
  have t := Depth.Unary.convert (2*n) (Gate.bits w k) []
  rw [exactBits h,List.append_nil,Gate.size] at t
  have d := discardT (min k (2*n)) (2*n-k)
  apply front final past _ rfl closed
  exact t.trans (.cons rfl ((Within.exactT d).mono (Nat.succ_le_succ (Nat.sub_le _ _))))
end Count
end GraphRegularity.Gate.Trial.Partition
