import TreeState
namespace GraphRegularity.Gate.Balanced
open Key.Post
variable (n i m t : ℕ) (l : Tape) (p : Prog)
theorem splitT (k : ℕ) :
    Within step k (.split n i m (2*k) t l p)
      (.split n i (m-k) 0 (t+k) (List.replicate (min m k) true ++ l) p) := by
  induction k generalizing m t l with
  | zero => simp; exact .exactT (.refl _)
  | succ k ih =>
    rw [Nat.mul_succ,show t+(k+1)=t+1+k by omega]
    cases m with
    | zero => exact .cons rfl (by simpa using ih 0 (t+1) l)
    | succ m =>
      rw [Nat.succ_sub_succ_eq_sub,show min (m+1) (k+1)=min m k+1 by omega,
        List.replicate_add,List.append_assoc]
      exact .cons rfl (ih _ _ _)
theorem enter (k : ℕ) (hk : 0 < k) :
    Within step (k+1) (.call n i m (2*k) l p)
      (.split n i (m-k) 0 k (pending (min m k) l) p) := by
  have a := splitT n i m 0 (false::l) p k
  rw [zero_add] at a
  refine .cons ?_ a
  cases k with
  | zero => omega
  | succ k => rw [Nat.mul_succ];simp [step]
theorem small (k : ℕ) (hk : 0 < k) (hm : m ≤ k) :
    Within step (k+1+(m+1+1)) (.call n i m (2*k) l p) (.call n i m k l p) := by
  have a := enter n i m l p k hk
  rw [min_eq_left hm,Nat.sub_eq_zero_of_le hm] at a
  have b := popT n i 0 k l p false m
  rw [zero_add,Bool.toNat_false,mul_zero,add_zero] at b
  exact a.trans (.cons rfl b)
theorem large (k : ℕ) (hk : 0 < k) (hm : k < m) :
    Within step (k+1+1) (.call n i m (2*k) l p)
      (.call n i (m-k) k (pending k l) (.fork::p)) := by
  have a := enter n i m l p k hk
  rw [min_eq_right hm.le] at a
  refine a.trans (.one ?_)
  cases e : m-k with
  | zero => omega
  | succ _ => rfl
theorem resume (k : ℕ) :
    Within step (k+1+1) (.back n i (pending k l) p) (.call n i k k l p) := by
  have a := popT n i 0 0 l p true k
  simp only [zero_add,Bool.toNat_true,mul_one] at a
  exact .cons (by cases k <;> rfl) a
theorem leaf (a : Fin n) :
    Within step (a.val+1+(n+1)+1) (.call n (a.val+1) 1 1 l p)
      (.back n a.val l (code (.leaf a) ++ p)) := by
  have u := idxT n a.val 0 l (.sep::p)
  have v := dimT n a.val 0 l (.sep::(List.replicate a.val .bit ++ .sep::p))
  rw [zero_add] at u v
  simp only [code,unary,List.cons_append,List.append_assoc]
  exact .cons rfl (u.trans v)
end GraphRegularity.Gate.Balanced
