import DirectedFlowCutGap.PhysicalPrefixLoop
import DirectedFlowCutGap.CompactFairWord

/-! Bound all counter and tape transfers, even on an unsuccessful probe
at the cap. No assumption on the solver or the bit distribution. -/
namespace DirectedFlowCutGap.PhysicalPrefixBill
open BinaryArithmetic (Bits value isZero predecessor isZero_spec predecessor_spec value_lt)
open CompactPrefixLoop (Probe extend_spec)
open PhysicalPrefixLoop (drive run)
open PrefixStateLoop (Trace)
open PhysicalPrefixRead (transfer reload exact_transfer bound)

theorem storage (bit : PMF Bool) (probe : Probe) (fuel seen : Bits) (spent prior : ℕ)
    {N W : ℕ} (small : seen.length + value fuel ≤ N) (wide : fuel.length ≤ W)
    (r : Trace) (mem : r ∈ (drive bit probe (transfer fuel seen) spent prior).support) :
    r.storage ≤ prior + (value fuel+1)*(bound (W+N) + 8) := by
  induction d : value fuel using Nat.strong_induction_on generalizing fuel seen spent prior with
  | h n ih =>
    have charge := (exact_transfer fuel seen (show fuel.length+seen.length ≤ W+N by omega)).2
    have base : prior + (transfer fuel seen).2 + 8 ≤
        prior + (n+1)*(bound (W+N) + 8) := by
      rw [Nat.succ_mul]
      omega
    rw [drive] at mem
    simp only [reload] at mem
    cases h : (probe seen).1 with
    | some frame =>
      simp only [h] at mem
      change r ∈ (PMF.pure _).support at mem
      rw [PMF.support_pure,Set.mem_singleton_iff] at mem
      subst r
      exact base
    | none =>
      by_cases zero : (isZero fuel).1 = true
      · simp only [h,dite_eq_ite,zero,ite_true] at mem
        change r ∈ (PMF.pure _).support at mem
        rw [PMF.support_pure,Set.mem_singleton_iff] at mem
        subst r
        exact base
      · simp only [h,dite_eq_right zero] at mem
        change r ∈ (PMF.bind bit _).support at mem
        rw [PMF.mem_support_bind_iff] at mem
        obtain ⟨b,_,hb⟩ := mem
        have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
        have pred := (predecessor_spec fuel).1
        have pw : (predecessor fuel).1.length ≤ W := by
          rw [(predecessor_spec fuel).2.1]
          exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt fuel)).trans wide)
        have fit : (CompactPrefixLoop.extend b seen).1.length + value (predecessor fuel).1 ≤ N := by
          rw [(extend_spec _ seen).1,List.length_append,List.length_cons,List.length_nil]
          omega
        have tail := ih _ (show value (predecessor fuel).1 < n by omega) _ _ _ _ fit pw hb rfl
        have next : value (predecessor fuel).1 + 1 = n := by omega
        rw [next] at tail
        rw [Nat.succ_mul]
        omega

end DirectedFlowCutGap.PhysicalPrefixBill
