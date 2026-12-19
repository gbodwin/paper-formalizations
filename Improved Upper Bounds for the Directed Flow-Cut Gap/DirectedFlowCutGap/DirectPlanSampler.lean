import DirectedFlowCutGap.DirectPlanEntry
import DirectedFlowCutGap.CompactCheckedGuarantee

/-! A reference sampler whose probe is prepared before the first request.
No execution charge is returned. Coupling is by the exact same bit action
in any lawful monad, including the state and probability monads. -/
namespace DirectedFlowCutGap.DirectPlanSampler
open BinaryArithmetic (Bits value predecessor predecessor_spec isZero isZero_spec)
open CompactPrefixLoop (Probe extend loop)
open PhysicalCoverAccess (Read)
open CompactFreshBits (Report)
open CompactTapeRequest (request)

abbrev Answer := Bits × Option Bits

def observe (r : Report) : Answer := (r.tape,r.frame)

variable {M : Type → Type} [Monad M]

def drive (bit : M Bool) (probe : Bits → Option Bits) (fuel seen : Bits) : M Answer :=
  match probe seen with
  | some f => pure (seen,some f)
  | none =>
    if _zero : (isZero fuel).1 = true then pure (seen,none)
    else do
      let b ← bit
      drive bit probe (predecessor fuel).1 (extend b seen).1
termination_by value fuel
decreasing_by
  have pos := Nat.pos_of_ne_zero (fun eq => _zero ((isZero_spec fuel).1.mpr eq))
  rw [(predecessor_spec fuel).1]
  omega

theorem agree [LawfulMonad M] (bit : M Bool) (p : Bits → Option Bits) (q : Probe)
    (eq : ∀ t, p t = (q t).1) (fuel seen : Bits) (spent : ℕ) :
    drive bit p fuel seen = observe <$> loop bit q fuel seen spent := by
  induction d : value fuel using Nat.strong_induction_on generalizing fuel seen spent with
  | h n ih =>
    rw [drive,loop,eq]
    cases h : (q seen).1 with
    | some f => simp only [map_pure]; rfl
    | none =>
      by_cases zero : (isZero fuel).1 = true
      · simp only [dite_eq_ite,zero,ite_true,map_pure]; rfl
      · simp only [dite_eq_right zero,map_bind]
        apply congrArg (Bind.bind bit)
        funext b
        have pos := Nat.pos_of_ne_zero (fun eq => zero ((isZero_spec fuel).1.mpr eq))
        have lt : value (predecessor fuel).1 < n := by rw [(predecessor_spec fuel).1]; omega
        exact ih _ lt _ _ _ rfl

def run {A : Type} (bit : M Bool) (input : Read A) (prepare : Unit → Bits → Option Bits)
    (s k : Bits) : M Answer :=
  match input.1 with
  | none => pure ([],none)
  | some _ => drive bit (prepare ()) (request s k).1 []

/-- Pass the computed value as an argument before the loop starts.
The retry closure receives the plan itself. -/
@[noinline] def launch {P : Type} (bit : M Bool) (probe : P → Bits → Option Bits)
    (plan : P) (s k : Bits) : M Answer :=
  drive bit (probe plan) (request s k).1 []

def vertex (bit : M Bool) (s k : Bits) : M Answer :=
  match (ChargedSourceAssembly.vertex s).1 with
  | none => pure ([],none)
  | some ⟨_,D⟩ =>
    launch bit (DirectPlanVertex.frame (value k) D) (DirectPlanVertex.prepare D) s k

def edge (bit : M Bool) (s k : Bits) : M Answer :=
  match (ChargedSourceAssembly.edge s).1 with
  | none => pure ([],none)
  | some ⟨_,D⟩ =>
    let data := EncodedEdgeInput.decodeInput D
    launch bit (DirectPlanEdge.frame (value k) data) (DirectPlanEdge.prepare data) s k

theorem vertex_run (bit : M Bool) (s k : Bits) :
    vertex bit s k = run bit (ChargedSourceAssembly.vertex s)
      (fun _ => DirectPlanEntry.vertex s k) s k := by
  unfold vertex run DirectPlanEntry.vertex
  cases (ChargedSourceAssembly.vertex s).1 with
  | none => rfl
  | some a => cases a; rfl

theorem edge_run (bit : M Bool) (s k : Bits) :
    edge bit s k = run bit (ChargedSourceAssembly.edge s)
      (fun _ => DirectPlanEntry.edge s k) s k := by
  unfold edge run DirectPlanEntry.edge
  cases (ChargedSourceAssembly.edge s).1 with
  | none => rfl
  | some a => cases a; rfl

private theorem check [LawfulMonad M] {A : Type} (bit : M Bool) (input : Read A)
    (prepare : Unit → Bits → Option Bits) (q : Probe)
    (eq : ∀ t, prepare () t = (q t).1) (s k : Bits) :
    run bit input prepare s k =
      observe <$> CompactCheckedPrefix.check input (fun _ => CompactPrefixLoop.run bit q s k) := by
  cases h : input.1 with
  | none => simp only [run,CompactCheckedPrefix.check,h,map_pure]; rfl
  | some a =>
    simp only [run,CompactCheckedPrefix.check,h,Functor.map_map]
    exact agree bit (prepare ()) q eq (request s k).1 [] ((request s k).2+4)

theorem paired [LawfulMonad M] (bit : M Bool) (s k : Bits) :
    vertex bit s k = observe <$> CompactCheckedPrefix.vertex bit s k ∧
    edge bit s k = observe <$> CompactCheckedPrefix.edge bit s k := by
  rw [vertex_run,edge_run]
  exact ⟨check bit (ChargedSourceAssembly.vertex s) (fun _ => DirectPlanEntry.vertex s k)
      _ (DirectPlanEntry.vertex_eq s k) s k,
    check bit (ChargedSourceAssembly.edge s) (fun _ => DirectPlanEntry.edge s k)
      _ (DirectPlanEntry.edge_eq s k) s k⟩

end DirectedFlowCutGap.DirectPlanSampler
