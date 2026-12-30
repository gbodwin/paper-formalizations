import OnlineReachabilityPreservers.AssignmentNativeTrial

/-! Charge once per unmatched field in the new adjacency. Compare strictly
with the budget after the entire product has been formed. -/
namespace OnlineReachabilityPreservers.AssignmentTrial
open OfflineNativeDecision (Symbol Word flag token rows Arc)
open StateTransition Turing Turing.TM2.Stmt StackIndexEmbedding
open StackMachineTag (Program)

variable (W : Forward)

def meter (s : Frame) (p b c k d : ℕ) :=
  {s with quota := units p, backup := units b, spent := units c, old := units k, new := units d}

def payRun (s : Frame) (p b c d : ℕ) :
    Run W .pay (meter s p b c 0 d) (some .reset) (meter s 0 (b+p) (c+p) 0 d) (p+1) := by
  induction p generalizing b c with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .reset,idle W,Function.update (tapes (meter s 0 b c 0 d)) (a 3) []⟩ : (machine W).Cfg) = _
    rw [set_quota]
    rfl
  | succ p ih =>
    have one : Run W .pay (meter s (p+1) b c 0 d) (some .pay) (meter s p (b+1) (c+1) 0 d) 1 := by
      let t := tapes (meter s (p+1) b c 0 d)
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .pay,idle W,Function.update
        (Function.update (Function.update t (a 3) (units p)) (a 4) (units (b+1))) (a 6) (units (c+1))⟩ :
          (machine W).Cfg) = _
      unfold t
      rw [set_quota,set_backup,set_spent]
      rfl
    simpa only [Nat.add_assoc,Nat.add_comm 1] using chain one (ih (b+1) (c+1))

def charge (s : Frame) (p c d : ℕ) :
    Run W .cancel (meter s p 0 c 0 (d+1)) (some .cancel) (meter s p 0 (c+p) 0 d) (2*p+3) := by
  have one : Run W .cancel (meter s p 0 c 0 (d+1)) (some .pay) (meter s p 0 c 0 d) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .pay,idle W,Function.update
      (Function.update (tapes (meter s p 0 c 0 (d+1))) (a 2) (units d)) (a 1) []⟩ : (machine W).Cfg) = _
    rw [set_new,set_old]
    rfl
  have pay := payRun W s p 0 c d
  rw [Nat.zero_add] at pay
  let t := tapes (meter s 0 p (c+p) 0 d)
  have back := (reset W).runAll (host := program W) rfl (units p) t rfl rfl
  have shape : (reset W).afterTapes (units p) [] t = tapes (meter s p 0 (c+p) 0 d) := by
    change Function.update (Function.update t (a 3) ([] ++ (units p).reverse ++ [])) (a 4) [] = _
    unfold t units
    rw [List.reverse_replicate,List.nil_append,List.append_nil,set_quota,set_backup]
    rfl
  rw [shape,show (units p).length = p from List.length_replicate] at back
  have total := chain (chain one pay) (show Run W .reset (meter s 0 p (c+p) 0 d)
    (some .cancel) (meter s p 0 (c+p) 0 d) (p+1) from back)
  rw [show 1+(p+1)+(p+1)=2*p+3 by omega] at total
  exact total

def product (s : Frame) (p c d : ℕ) :
    Run W .cancel (meter s p 0 c 0 d) (some .check) (meter s p 0 (c+p*d) 0 0) (d*(2*p+3)+1) := by
  induction d generalizing c with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_mul]
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .check,idle W,
      Function.update (tapes (meter s p 0 c 0 0)) (a 2) []⟩ : (machine W).Cfg) = _
    rw [set_new]
    rfl
  | succ d ih =>
    have all := chain (charge W s p c d) (ih (c+p))
    rw [Nat.mul_succ,Nat.succ_mul]
    rw [show c+(p*d+p)=c+p+p*d by omega,show d*(2*p+3)+(2*p+3)+1=(2*p+3)+(d*(2*p+3)+1) by omega]
    exact all

def cancelRun (s : Frame) (p k d : ℕ) :
    Run W .cancel (meter s p 0 0 k (k+d)) (some .check) (meter s p 0 (p*d) 0 0)
      (k+(d*(2*p+3)+1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add] using product W s p 0 d
  | succ k ih =>
    have one : Run W .cancel (meter s p 0 0 (k+1) (k+d+1)) (some .cancel) (meter s p 0 0 k (k+d)) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .cancel,idle W,Function.update
        (Function.update (tapes (meter s p 0 0 (k+1) (k+d+1))) (a 2) (units (k+d)))
        (a 1) (units k)⟩ : (machine W).Cfg) = _
      rw [set_new,set_old]
      rfl
    rw [show k+1+d=k+d+1 by omega]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using chain one ih

end OnlineReachabilityPreservers.AssignmentTrial
