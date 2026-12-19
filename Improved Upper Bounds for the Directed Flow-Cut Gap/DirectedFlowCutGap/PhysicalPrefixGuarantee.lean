import DirectedFlowCutGap.PhysicalPrefixChecked
import DirectedFlowCutGap.PrefixAddressedGuarantee

/-! The addressed source check and two-word retry interface preserve
validity, minimal consumption and simultaneous approximation. -/
namespace DirectedFlowCutGap.PhysicalPrefixGuarantee
open BinaryArithmetic (Bits value)
open CompactPrefixSuccess (GoodV GoodE)
open CompactPrefixCost (First)
open CompactFairWord (coin)
open PhysicalPrefixChecked (vertex edge)
open PrefixStateLoop (Trace)
open CompactFreshBits (Report)
open PrefixAddressedOutcome (answer result)
open FiniteAmplification (probability)

private theorem project {p q : PMF Trace}
    (same : (Trace.report <$> p) = (Trace.report <$> q)) :
    p.map answer = q.map answer := by
  change p.map Trace.report = q.map Trace.report at same
  have eq := congrArg (fun d : PMF Report => d.map result) same
  rw [PMF.map_comp,PMF.map_comp] at eq
  exact eq

theorem outcome (s k : Bits) :
    (vertex coin s k).map answer = (CompactCheckedPrefix.vertex coin s k).map result ∧
    (edge coin s k).map answer = (CompactCheckedPrefix.edge coin s k).map result := by
  obtain ⟨v,e⟩ := PhysicalPrefixChecked.paired coin s k
  obtain ⟨a,b⟩ := PrefixAddressedOutcome.outcome s k
  exact ⟨(project v).trans a,(project e).trans b⟩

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

theorem valid (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support,
        First (CompactBinarySolver.vertex s k) r.report ∧ ∃ f a, r.report.frame = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,[]⟩ ∧
        EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support,
        First (CompactBinarySolver.edge s k) r.report ∧ ∃ f a, r.report.frame = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,[]⟩ ∧
        EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by

  constructor
  · intro n D parsed t mem
    obtain ⟨r,hr,eq⟩ := (witness s k).1 t mem
    have h := (CompactCheckedGuarantee.valid s k).1 D parsed r hr
    simp only [answer,result,Prod.mk.injEq] at eq
    unfold First at h ⊢
    rw [eq.1,eq.2]
    exact h
  · intro n D parsed t mem
    obtain ⟨r,hr,eq⟩ := (witness s k).2 t mem
    have h := (CompactCheckedGuarantee.valid s k).2 D parsed r hr
    simp only [answer,result,Prod.mk.injEq] at eq
    unfold First at h ⊢
    rw [eq.1,eq.2]
    exact h

theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (vertex coin src k) (fun r => ¬ GoodV ε C D r.report.frame) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (edge coin src k)
        (fun r => ¬ GoodE ε C D r.report.frame) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by

  obtain ⟨C,h,v,e⟩ := CompactCheckedGuarantee.paired ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D s parsed feasible
    exact le_trans (events s k (fun _ f => ¬ GoodV ε C D f)).1.le (v k D s parsed feasible)
  · intro n k D s parsed feasible
    exact le_trans (events s k (fun _ f => ¬ GoodE ε C D f)).2.le (e k D s parsed feasible)

end DirectedFlowCutGap.PhysicalPrefixGuarantee
