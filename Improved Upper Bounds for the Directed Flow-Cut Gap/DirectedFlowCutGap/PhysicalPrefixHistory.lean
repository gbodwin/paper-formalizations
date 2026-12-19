import DirectedFlowCutGap.PhysicalPrefixHeap
import DirectedFlowCutGap.PhysicalPrefixBill

/-! Total storage if one retains every completed readback heap in a
retry history. This only counts the final heap of each transfer. -/
namespace DirectedFlowCutGap.PhysicalPrefixHistory
open BinaryArithmetic (Bits value predecessor predecessor_spec isZero isZero_spec value_lt)
open PhysicalPrefixHeap (limit span image)
open ImmutableReferenceSimulation (CopyHeapExec)
open CompactPrefixLoop (Probe extend extend_spec)
open PhysicalPrefixRead (transfer reload)
open PhysicalPrefixLoop (drive)
open PrefixStateLoop (Trace)

def Captured (fuel seen : Bits) (cells bits copying : ℕ) : Prop :=
  ∃ s a b, PhysicalPrefixWrite.write fuel seen = some s ∧
    AddressedCompactReadback.query s.state [] = some a ∧
    AddressedCompactReadback.query a.state [true] = some b ∧
    a.payload = some fuel ∧ b.payload = some seen ∧
    cells = b.state.heap.length ∧ bits = span b.state.heap ∧
    CopyHeapExec b.state.heap b.state.heap copying

inductive History (probe : Probe) :
    Bits → Bits → Bits → Option Bits → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | last {fuel seen : Bits} {cells bits copying : ℕ}
      (captured : Captured fuel seen cells bits copying)
      (stop : (probe seen).1 ≠ none ∨ (isZero fuel).1 = true) :
      History probe fuel seen seen (probe seen).1 1 cells bits copying ((transfer fuel seen).2+8)
  | step {fuel seen tape : Bits} {frame : Option Bits} {b : Bool}
      {cells bits copying count restCells restBits restCopy fee : ℕ}
      (captured : Captured fuel seen cells bits copying)
      (miss : (probe seen).1 = none) (more : (isZero fuel).1 ≠ true)
      (tail : History probe (predecessor fuel).1 (extend b seen).1 tape frame
        count restCells restBits restCopy fee) :
      History probe fuel seen tape frame (count+1)
        (cells+restCells) (bits+restBits) (copying+restCopy) ((transfer fuel seen).2+8+fee)

set_option maxHeartbeats 900000 in
theorem retained (bit : PMF Bool) (probe : Probe) (fuel seen : Bits) (spent prior : ℕ)
    {N W : ℕ} (small : seen.length + value fuel ≤ N) (wide : fuel.length ≤ W)
    (r : Trace) (mem : r ∈ (drive bit probe (transfer fuel seen) spent prior).support) :
    let h := limit (W+N)
    ∃ count cells bits copying fee,
      History probe fuel seen r.report.tape r.report.frame count cells bits copying fee ∧
      count+seen.length = r.report.tape.length+1 ∧ count ≤ value fuel+1 ∧
      cells ≤ count*h ∧ bits ≤ count*(h*(2*h+3)) ∧ copying ≤ count*(10*(h+1)^2) ∧
      r.storage = prior+fee := by
  dsimp only
  induction d : value fuel using Nat.strong_induction_on generalizing fuel seen spent prior with
  | h n ih =>
    obtain ⟨s,a,b,w,q1,q2,v1,v2,space,size,cp,cert,bound⟩ :=
      image fuel seen (show fuel.length+seen.length ≤ W+N by omega)
    have captured : Captured fuel seen b.state.heap.length (span b.state.heap) cp :=
      ⟨s,a,b,w,q1,q2,v1,v2,rfl,rfl,cert⟩
    rw [drive] at mem
    simp only [reload] at mem
    cases hit : (probe seen).1 with
    | some f =>
      simp only [hit] at mem
      change r ∈ (PMF.pure _).support at mem
      rw [PMF.support_pure,Set.mem_singleton_iff] at mem
      subst r
      have last := History.last (probe:=probe) captured (Or.inl (by rw [hit]; simp))
      rw [hit] at last
      refine ⟨1,_,_,_,_,last,?_,?_,?_,?_,?_,?_⟩ <;> (try simp only [one_mul]) <;> omega
    | none =>
      by_cases zero : (isZero fuel).1 = true
      · simp only [hit,dite_eq_ite,zero,ite_true] at mem
        change r ∈ (PMF.pure _).support at mem
        rw [PMF.support_pure,Set.mem_singleton_iff] at mem
        subst r
        have last := History.last (probe:=probe) captured (Or.inr zero)
        rw [hit] at last
        refine ⟨1,_,_,_,_,last,?_,?_,?_,?_,?_,?_⟩ <;> (try simp only [one_mul]) <;> omega
      · simp only [hit,dite_eq_right zero] at mem
        change r ∈ (PMF.bind bit _).support at mem
        rw [PMF.mem_support_bind_iff] at mem
        obtain ⟨next,_,t⟩ := mem
        have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
        have pred := (predecessor_spec fuel).1
        have pw : (predecessor fuel).1.length ≤ W := by
          rw [(predecessor_spec fuel).2.1]
          exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt fuel)).trans wide)
        have len : (extend next seen).1.length = seen.length+1 := by
          rw [(extend_spec _ _).1,List.length_append,List.length_cons,List.length_nil]
        have fit : (extend next seen).1.length + value (predecessor fuel).1 ≤ N := by omega
        obtain ⟨k,c,u,p,f,hist,number,steps,slots,words,copy,fee⟩ :=
          ih _ (show value (predecessor fuel).1 < n by omega) _ _ _ _ fit pw t rfl
        refine ⟨_,_,_,_,_,History.step captured hit zero hist,?_,?_,?_,?_,?_,?_⟩ <;>
          (try rw [Nat.succ_mul k]) <;> omega

end DirectedFlowCutGap.PhysicalPrefixHistory
