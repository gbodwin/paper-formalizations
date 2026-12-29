import DepthUnary
namespace GraphRegularity.Gate.Depth.Unary

theorem convert (c : ℕ) (x r : Tape) :
    Within step (x.length*(c+1+1)) (.go (x.reverse ++ r) 0 c)
      (.go r (min (val x) c) (c-val x)) := by
  induction x generalizing r with
  | nil =>
    simp only [List.length_nil,zero_mul,List.reverse_nil,List.nil_append,val,Nat.zero_min,Nat.sub_zero]
    exact .exactT (.refl _)
  | cons b x ih =>
    rw [List.length_cons,Nat.succ_mul,List.reverse_cons,List.append_assoc,List.singleton_append,val]
    exact (ih _).trans (digit r c (val x) b)

theorem groupT (v j t : ℕ) (h : j ≤ 4) :
    Trace step (v+1) (.group v j t) (.done (t+(v+(4-j))/5)) := by
  induction v generalizing j t with
  | zero =>
    rw [show t+(0+(4-j))/5 = t by omega]
    exact .cons rfl (.refl _)
  | succ v ih =>
    cases j with
    | zero =>
      rw [show t+(v+1+(4-0))/5 = t+1+(v+(4-4))/5 by omega]
      exact .cons rfl (ih _ _ le_rfl)
    | succ j =>
      rw [show v+1+(4-(j+1)) = v+(4-j) by omega]
      exact .cons rfl (ih _ _ (by omega))
theorem skipT (v j : ℕ) : Trace step (v+1) (.skip v j) (.done ((v-j)/5)) := by
  induction v generalizing j with
  | zero => rw [Nat.zero_sub]; exact .cons rfl (.refl _)
  | succ v ih =>
    cases j with
    | zero =>
      rw [show (v+1-0)/5 = 0+(v+(4-3))/5 by omega]
      exact .cons rfl (groupT _ _ _ (by decide))
    | succ j => rw [Nat.succ_sub_succ]; exact .cons rfl (ih _)
theorem discardT (v r : ℕ) :
    Trace step (r+1) (.discard v r) (.skip v 4) := by
  induction r with
  | zero => exact .cons rfl (.refl _)
  | succ _ ih => exact .cons rfl ih

def cost (n w : ℕ) := n+1+w*(cap n+1+1)+(cap n+1+1)+(cap n+1)
theorem run (n w k : ℕ) (h : k < 2^w) :
    Within step (cost n w) (.init n 4 (bits w k).reverse)
      (.done (min n ((k-4)/5))) := by
  have a := initT (bits w k).reverse n 4
  have t := convert (cap n) (bits w k) []
  rw [exactBits h,List.append_nil,size] at t
  have d := discardT (min k (cap n)) (cap n-k)
  have u := skipT (min k (cap n)) 4
  rw [show (min k (cap n)-4)/5 = min n ((k-4)/5) by unfold cap; omega] at u
  exact (((Within.exactT a).trans t).trans
    (.cons rfl ((Within.exactT d).mono (Nat.succ_le_succ (Nat.sub_le _ _))))).trans
    ((Within.exactT u).mono (Nat.succ_le_succ (min_le_right _ _)))
end GraphRegularity.Gate.Depth.Unary
