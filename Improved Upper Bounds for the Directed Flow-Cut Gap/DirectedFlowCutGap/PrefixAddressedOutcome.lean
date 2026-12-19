import DirectedFlowCutGap.PrefixAddressedParser

/-! Preserve the joint tape and frame law at the addressed source entry
after projecting away the two work counters. -/
namespace DirectedFlowCutGap.PrefixAddressedOutcome
open BinaryArithmetic (Bits)
open CompactFreshBits (Report)
open CompactFairWord (coin)
open PrefixStateLoop (Trace)
open PrefixAddressedParser (vertex edge observe)
open FiniteAmplification (probability)

def result (r : Report) := (r.tape,r.frame)
def answer (t : Trace) := result t.report

private theorem project {p q : PMF Trace} {r : PMF Report}
    (same : (observe <$> p) = (observe <$> q))
    (old : (Trace.report <$> q) = r) : p.map answer = r.map result := by
  change p.map observe = q.map observe at same
  change q.map Trace.report = r at old
  have eq := congrArg (fun d : PMF (Bits × Option Bits × ℕ) =>
    d.map (fun x => (x.1,x.2.1))) same
  rw [PMF.map_comp,PMF.map_comp] at eq
  rw [← old,PMF.map_comp]
  exact eq

theorem outcome (s k : Bits) :
    (vertex coin s k).map answer = (CompactCheckedPrefix.vertex coin s k).map result ∧
    (edge coin s k).map answer = (CompactCheckedPrefix.edge coin s k).map result := by
  obtain ⟨v,e⟩ := PrefixAddressedParser.paired coin s k
  obtain ⟨a,b⟩ := PrefixStateChecked.paired coin s k
  exact ⟨project v a,project e b⟩

theorem events (s k : Bits) (bad : Bits → Option Bits → Prop) :
    probability (vertex coin s k) (fun t => bad t.report.tape t.report.frame) =
      probability (CompactCheckedPrefix.vertex coin s k) (fun r => bad r.tape r.frame) ∧
    probability (edge coin s k) (fun t => bad t.report.tape t.report.frame) =
      probability (CompactCheckedPrefix.edge coin s k) (fun r => bad r.tape r.frame) := by
  have push {p : PMF Trace} {q : PMF Report} (eq : p.map answer = q.map result) :
      probability p (fun t => bad t.report.tape t.report.frame) =
        probability q (fun r => bad r.tape r.frame) := by
    have h := congrArg (fun d : PMF (Bits × Option Bits) => probability d (fun x => bad x.1 x.2)) eq
    unfold probability at h
    rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply] at h
    exact h
  exact ⟨push (outcome s k).1,push (outcome s k).2⟩

theorem witness (s k : Bits) :
    (∀ t ∈ (vertex coin s k).support,
      ∃ r ∈ (CompactCheckedPrefix.vertex coin s k).support, answer t = result r) ∧
    (∀ t ∈ (edge coin s k).support,
      ∃ r ∈ (CompactCheckedPrefix.edge coin s k).support, answer t = result r) := by
  have lift {p : PMF Trace} {q : PMF Report} (eq : p.map answer = q.map result)
      (t : Trace) (mem : t ∈ p.support) : ∃ r ∈ q.support, answer t = result r := by
    have h : answer t ∈ (p.map answer).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨t,mem,rfl⟩
    rw [eq,PMF.mem_support_map_iff] at h
    obtain ⟨r,h₁,h₂⟩ := h
    exact ⟨r,h₁,h₂.symm⟩
  exact ⟨lift (outcome s k).1,lift (outcome s k).2⟩

end DirectedFlowCutGap.PrefixAddressedOutcome
