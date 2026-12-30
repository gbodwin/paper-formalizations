import OnlineReachabilityPreservers.OfflineNativeTape
import OnlineReachabilityPreservers.SteinerStackOutputSize

/-! Sweep all non-output stacks, charging only the remaining symbols and a final halt. -/

namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

namespace Sweep
variable {K L S : Type} [DecidableEq K]

def code (idle : S) (save : Option Symbol → S) (read : S → Option Symbol)
    (again : L) : List K → Program K Symbol L S
  | [] => load (fun _ => idle) halt
  | k::ks => pop k (fun _ => save) <|
      branch (fun r => (read r).isSome)
        (load (fun _ => idle) (goto fun _ => again)) (code idle save read again ks)

def first (t : K → Word) (ks : List K) := ks.find? fun k => !(t k).isEmpty

variable (idle : S) (save : Option Symbol → S) (read : S → Option Symbol) (again : L)

theorem one (back : ∀ x, read (save x) = x)
    (t : K → Word) (ks : List K) (s : S) :
    TM2.stepAux (code idle save read again ks) s t =
      match first t ks with
      | none => ⟨none,idle,t⟩
      | some k => ⟨some again,idle,Function.update t k (t k).tail⟩ := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    cases h : t k with
    | nil =>
      have same : Function.update t k [] = t :=
        (congrArg (Function.update t k) h.symm).trans (Function.update_eq_self ..)
      simp only [code,TM2.stepAux,h,List.head?_nil,List.tail_nil,same,back,Option.isSome_none,
        Bool.cond_false,first,List.find?_cons,List.isEmpty_nil,Bool.not_true]
      exact ih _
    | cons x xs =>
      simp only [code,TM2.stepAux,h,List.head?_cons,List.tail_cons,back,Option.isSome_some,
        Bool.cond_true,first,List.find?_cons,List.isEmpty_cons,Bool.not_false]

variable [Fintype K]
def mass (t : K → Word) := ∑ k, (t k).length

theorem decrease (t : K → Word) (k : K) (alive : (t k).isEmpty = false) :
    mass (Function.update t k (t k).tail)+1 = mass t := by
  let u := Function.update t k (t k).tail
  have drop : (u k).length+1 = (t k).length := by
    rw [show u k = (t k).tail from Function.update_self ..]
    cases h : t k <;> simp_all
  have other : ∑ j ∈ Finset.univ.erase k, (u j).length =
      ∑ j ∈ Finset.univ.erase k, (t j).length := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show u j = t j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  change (∑ j, (u j).length)+1 = ∑ j, (t j).length
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),other,Nat.add_assoc,drop,
    Finset.sum_erase_add _ _ (Finset.mem_univ k)]

noncomputable def run {host : L → Program K Symbol L S} (out : K) (ks : List K)
    (cover : ∀ k, k ∈ ks ↔ k ≠ out) (back : ∀ x, read (save x) = x)
    (on : host again = code idle save read again ks)
    (t : K → Word) :
    EvalsToInTime (TM2.step host) ⟨some again,idle,t⟩
      (some ⟨none,idle,fun k => if k=out then t out else []⟩) (mass t+1) := by
    have step : TM2.step host ⟨some again,idle,t⟩ =
        some (match first t ks with
        | none => ⟨none,idle,t⟩
        | some k => ⟨some again,idle,Function.update t k (t k).tail⟩) := by
      change some (TM2.stepAux (host again) idle t) = _
      rw [on,one idle save read again back]
    cases h : first t ks with
    | none =>
      rw [h] at step
      have same : t = fun k => if k=out then t out else [] := by
        funext k
        by_cases e : k = out
        · simp [e]
        · simp only [e, ↓reduceIte]
          have z := List.find?_eq_none.mp h k ((cover k).mpr e)
          simpa using z
      exact ⟨⟨1,step.trans (congrArg some (congrArg (TM2.Cfg.mk none idle) same))⟩,
        Nat.succ_le_succ (Nat.zero_le _)⟩
    | some k =>
      have alive : (t k).isEmpty = false := by simpa using List.find?_some h
      have dec := decrease t k alive
      have diff := (cover k).mp (List.mem_of_find?_eq_some h)
      rw [h] at step
      have next := run out ks cover back on (Function.update t k (t k).tail)
      rw [Function.update_of_ne diff.symm] at next
      have a : EvalsToInTime (TM2.step host) ⟨some again,idle,t⟩
          (some ⟨some again,idle,Function.update t k (t k).tail⟩) 1 := ⟨⟨1,step⟩,le_rfl⟩
      have all := EvalsToInTime.trans _ _ _ _ _ _ a next
      exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
termination_by mass t
decreasing_by exact Nat.lt_of_succ_le dec.le

end Sweep

end OnlineReachabilityPreservers.OfflineScc
