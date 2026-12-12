import DirectedFlowCutGap.DeferredLiftTrial

/-! The first-success parameter and residual family agree with the
eager computation after applying the common paid mask pointwise. -/
namespace DirectedFlowCutGap.DeferredLiftScan

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredPrunedScan (measure measure_eq)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredAutomaticMultiplier (run)
open DeferredLiftTrial (Family materialize trial trial_spec)
open RationalCheckedFactorScan (scan)
open SelectedRowPlan (overhead overhead_mono overhead_eval)

def mapFound {α β : Type} (f : α → β) (pair : ℕ × α) : ℕ × β := (pair.1,f pair.2)

theorem scan_map {α β : Type} (f : α → β) (left : ℕ → Option α × ℕ)
    (right : ℕ → Option β × ℕ) (bound t : ℕ)
    (agree : ∀ a, a ≤ t → (left a).1.map f = (right a).1 ∧ (left a).2 ≤ (right a).2+bound) :
    (scan left t).1.map (mapFound f) = (scan right t).1 ∧
      (scan left t).2 ≤ (scan right t).2+t*bound := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    obtain ⟨matchPrev,paid⟩ := ih (fun a ha => agree a (Nat.le_succ_of_le ha))
    rw [scan,scan]
    cases prev : (scan left t).1 with
    | none =>
      have miss : (scan right t).1 = none := by rw [← matchPrev,prev]; rfl
      obtain ⟨same,cost⟩ := agree (t+1) le_rfl
      simp only [miss,← same,Option.map_map,Function.comp_def,mapFound,Nat.succ_mul]
      exact ⟨trivial,by omega⟩
    | some pair =>
      have hit : (scan right t).1 = some (mapFound f pair) := by rw [← matchPrev,prev]; rfl
      simp only [hit,prev,Option.map_some,Nat.succ_mul]
      exact ⟨trivial,by omega⟩

abbrev Output := Σ n, ℕ × Family n

def recover (out : Output) : MeasuredCheckedFactorWire.Output :=
  ⟨out.1,out.2.1,materialize out.2.2⟩

def zero (n : ℕ) : Adjacency n := Vector.replicate n (Vector.replicate n false)

theorem zero_materialize (n : ℕ) : materialize (zero n,[∅]) = [∅] := by
  have mask : MeasuredCommonArcs.maskSupport (zero n) = ∅ := by
    ext e
    simp [zero]
  simp [materialize,SelectedResidualDraw.lift,mask]

def solve (source : Bits) : Option Output × ℕ :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let span := measure source
      let found := scan (trial A w params.1.2 span.1) n
      (found.1.map (fun pair => ⟨n,pair⟩),input.2+found.2+9+params.2+span.2)
    else (some ⟨n,0,zero n,[∅]⟩,input.2+3+params.2+(n*n+2*n+2))

def cap {R : Type*} [Semiring R] (x : R) := x*overhead x+(x*x+2*x+2)

theorem cap_eval (p : Polynomial ℕ) (x : ℕ) : (cap p).eval x = cap (p.eval x) := by
  simp only [cap,overhead_eval,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat]

theorem solve_spec (source : Bits) :
    (solve source).1.map recover = (MeasuredRoundScan.solve source).1 ∧
    (solve source).2 ≤ (MeasuredRoundScan.solve source).2+cap source.length ∧
    ∀ out, (solve source).1 = some out → out.1 ≤ source.length := by
  cases parsed : (unpackPaid source).1 with
  | none => simp [solve,MeasuredRoundScan.solve,parsed]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have dim := (unpack_fields ((unpackPaid_value source).symm.trans parsed)).1
    simp only [solve,MeasuredRoundScan.solve,parsed,measure_eq]
    split
    · let m := (run A w).1.2
      obtain ⟨same,cost⟩ := scan_map materialize (trial A w m source.length)
        (MeasuredRoundTrial.trial A w m source.length) (overhead n) n
        (trial_spec A w m source.length)
      dsimp only [m] at same cost
      have room : n*overhead n ≤ cap source.length :=
        (Nat.mul_le_mul dim (overhead_mono dim)).trans (Nat.le_add_right ..)
      refine ⟨?_,by omega,?_⟩
      · rw [← same]
        simp only [Option.map_map,Function.comp_def,recover,mapFound]
      · intro out h
        obtain ⟨pair,_,rfl⟩ := Option.map_eq_some_iff.mp h
        exact dim
    · have room : n*n+2*n+2 ≤ cap source.length := by
        refine le_trans ?_ (Nat.le_add_left _ _)
        gcongr
      simp only [Option.map_some,recover,zero_materialize]
      refine ⟨trivial,by omega,?_⟩
      intro out h
      rw [← Option.some.inj h]
      exact dim

end DirectedFlowCutGap.DeferredLiftScan
