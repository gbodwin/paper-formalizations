import DirectedFlowCutGap.EncodedFrameStack
import DirectedFlowCutGap.PhysicalAmplifiedVertexSolver
import DirectedFlowCutGap.BinaryRowFrameCodec
import DirectedFlowCutGap.AddressedLiveSampleLoad
import DirectedFlowCutGap.MachineCoverRowChoice

/-! The work of earlier rows remains available when a later row runs out of tape. -/
namespace DirectedFlowCutGap.PaidVertexSampling

open BinaryArithmetic BinaryFractionalRows BinaryRational EncodedVertexSolver
open RetainedGridState (Flags)
open PhysicalIntegerRounding (Result)
open PhysicalCoverAccess (Read)
open PackedWordPairTable (Extends)

abbrev Runner (n : ℕ) := ℕ → RoundingInput n → Bits → Read (Result n)

private theorem score_adds {n : ℕ} {costs : Row n} (mask : Flags n) (head tail : ℕ)
    (prior : Option (ChargedCutSelection.Scored costs)) :
    let s := ChargedCutSelection.select (mask,0) (prior,0)
    ChargedCutSelection.select (mask,head) (prior,tail) = (s.1,head+tail+s.2) := by
  unfold ChargedCutSelection.select
  dsimp only
  cases prior <;> simp only [Nat.zero_add,Nat.add_assoc]

private abbrev RowResult {n : ℕ} (D : BinaryFractionalGuesses.Input n) :=
  (Option (ChargedCutSelection.Scored D.costs) × ℕ) × Bits

private def selectResult {n : ℕ} {D : BinaryFractionalGuesses.Input n} (a : Result n)
    (tail : RowResult D) : Read (RowResult D) :=
  let score := ChargedCutSelection.select (a.mask,0) (tail.1.1,0)
  (some ((score.1,a.paid+tail.1.2+score.2),tail.2),score.2)

def chooseRowsWith {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) : List (FractionalCoverRawCore.RawRow n) → Bits → Read (RowResult D)
  | [], tape => (some ((none,1),tape),1)
  | y::ys, tape =>
      let r : Read (RowResult D) := do
        let a ← round T ⟨D.adjacency,y,costs⟩ tape
        let rest ← chooseRowsWith D costs round T ys a.suffix
        selectResult a rest
      (r.1,r.2+4)

private theorem chooseRows_cons {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (y : FractionalCoverRawCore.RawRow n) (ys : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    chooseRowsWith D costs round T (y::ys) tape=match first.1 with
      | none => (none,first.2+4)
      | some a =>
        let rest := chooseRowsWith D costs round T ys a.suffix
        let chosen := match rest.1 with
          | none => Read.failure
          | some tail => selectResult a tail
        (chosen.1,first.2+rest.2+chosen.2+4) := by
  let first := round T ⟨D.adjacency,y,costs⟩ tape
  let more (a : Result n) := Read.bind (chooseRowsWith D costs round T ys a.suffix) (selectResult a)
  change ((Read.bind first more).1,(Read.bind first more).2+4)=_
  cases h : first.1 with
  | none =>
    simp only [Read.bind,h]
    rfl
  | some a =>
    simp only [Read.bind,h,more]
    cases (chooseRowsWith D costs round T ys a.suffix).1 with
    | none => rfl
    | some result =>
      simp only [Nat.add_assoc]
      rfl

private def selectResultWithControl {n : ℕ} {D : BinaryFractionalGuesses.Input n} (a : Result n)
    (tail : RowResult D) : Read (RowResult D) × ℕ :=
  let score := ChargedCutSelection.selectWithControl (a.mask,0) (tail.1.1,0)
  let paid := CachedScalarRead.sumMeasured [a.paid,tail.1.2,score.1.2]
  ((some ((score.1.1,paid.1),tail.2),score.1.2),score.2+paid.2+4)

private theorem selectResultWithControl_reference {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (a : Result n) (tail : RowResult D) :
    (selectResultWithControl a tail).1=selectResult a tail := by
  simp only [selectResultWithControl,selectResult,ChargedCutSelection.selectWithControl_value,
    CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

def chooseRowsWithSelectionWork {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → Bits → Read (RowResult D) × ℕ
  | [], tape => ((some ((none,1),tape),1),1)
  | y::ys, tape =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    match first.1 with
    | none =>
      let amount := BinaryNaturalOperations.add first.2 4
      ((none,amount.1),amount.2+4)
    | some a =>
      let rest := chooseRowsWithSelectionWork D costs round T ys a.suffix
      let chosen : Read (RowResult D) × ℕ := match rest.1.1 with
        | none => (Read.failure,0)
        | some tail => selectResultWithControl a tail
      let amount := CachedScalarRead.sumMeasured [first.2,rest.1.2,chosen.1.2,4]
      ((chosen.1.1,amount.1),rest.2+chosen.2+amount.2+8)

theorem chooseRowsWithSelectionWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    (chooseRowsWithSelectionWork D costs round T rows tape).1=chooseRowsWith D costs round T rows tape := by
  induction rows generalizing tape with
  | nil => rfl
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    simp only [chooseRowsWithSelectionWork,chooseRows_cons]
    cases h : first.1 with
    | none =>
      simp only [BinaryNaturalOperations.add_value]
    | some a =>
      dsimp only
      rw [ih a.suffix]
      let rest := chooseRowsWith D costs round T ys a.suffix
      cases later : rest.1 with
      | none =>
        simp only [Read.failure,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      | some tail =>
        simp only [selectResultWithControl_reference,
          CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

private def selectedRowBudget {R : Type*} [Semiring R] (n B : R) : R :=
  ChargedCutSelection.rowSelectionBudget n B+3*(96*(B+2)^2+4)+5

private theorem selectResultWithControl_paid {n B : ℕ} {D : BinaryFractionalGuesses.Input n}
    (a : Result n) (tail : RowResult D)
    (charge : (selectResult a tail).2.size≤B)
    (value : (a.paid+tail.1.2+(selectResult a tail).2).size≤B) :
    (selectResultWithControl a tail).2 ≤ selectedRowBudget n B := by
  let chosen := ChargedCutSelection.selectWithControl (a.mask,0) (tail.1.1,0)
  let prior := selectResult a tail
  let amounts := [a.paid,tail.1.2,chosen.1.2]
  have price : chosen.2≤ChargedCutSelection.rowSelectionBudget n B :=
    ChargedCutSelection.selectWithControl_paid (a.mask,0) (tail.1.1,0) charge
  have same : chosen.1.2=prior.2 := congrArg Prod.snd (ChargedCutSelection.selectWithControl_value ..)
  have sumWidth : amounts.sum.size≤B := by
    simpa only [amounts,same,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using value
  have addition := CachedScalarRead.sum_paid amounts sumWidth
  simp only [amounts,List.length_cons,List.length_nil] at addition
  change chosen.2+(CachedScalarRead.sumMeasured [a.paid,tail.1.2,chosen.1.2]).2+4≤_
  unfold selectedRowBudget
  omega

def rowWorkBudget {R : Type*} [Semiring R] (n B : R) : R :=
  selectedRowBudget n B+4*(96*(B+2)^2+4)+9+BinaryRawRational.budget B+8

theorem chooseRowsWithSelectionWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (paid : (chooseRowsWith D costs round T rows tape).2.size≤B)
    (returned : ∀ out ∈ (chooseRowsWith D costs round T rows tape).1, out.1.2.size≤B) :
    (chooseRowsWithSelectionWork D costs round T rows tape).2≤rows.length*rowWorkBudget n B+1 := by
  induction rows generalizing tape with
  | nil => simp only [chooseRowsWithSelectionWork,List.length_nil,Nat.zero_mul,Nat.zero_add,le_refl]
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    let before := chooseRowsWith D costs round T (y::ys) tape
    cases h : first.1 with
    | none =>
      have original : before=(none,first.2+4) := by
        unfold before
        rw [chooseRows_cons]
        change (match first.1 with | none => _ | some _ => _) = _
        rw [h]
      have cap : (first.2+4).size≤B := by simpa only [before,original] using paid
      have a := (Nat.size_le_size (Nat.le_add_right first.2 4)).trans cap
      have b := (Nat.size_le_size (Nat.le_add_left 4 first.2)).trans cap
      have add := BinaryNaturalOperations.add_paid a b
      simp only [chooseRowsWithSelectionWork,show (round T ⟨D.adjacency,y,costs⟩ tape).1=none from h]
      change (BinaryNaturalOperations.add first.2 4).2+4≤_
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold rowWorkBudget
      omega
    | some a =>
      let rest := chooseRowsWith D costs round T ys a.suffix
      let next := chooseRowsWithSelectionWork D costs round T ys a.suffix
      let chosen : Read (RowResult D) := match rest.1 with
        | none => Read.failure
        | some out => selectResult a out
      let measured : Read (RowResult D) × ℕ := match rest.1 with
        | none => (Read.failure,0)
        | some out => selectResultWithControl a out
      let fees := [first.2,rest.2,chosen.2,4]
      have original : before=(chosen.1,first.2+rest.2+chosen.2+4) := by
        unfold before
        rw [chooseRows_cons]
        change (match first.1 with | none => _ | some _ => _) = _
        rw [h]
      have sum : fees.sum=before.2 := by
        rw [original]
        simp only [fees,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      have fits {x : ℕ} (rel : x≤fees.sum) : x.size≤B := by
        apply (Nat.size_le_size (rel.trans_eq sum)).trans paid
      have tailFee : rest.2.size≤B := fits (by simp only [fees,List.sum_cons,List.sum_nil]; omega)
      have headFee : chosen.2.size≤B := fits (by simp only [fees,List.sum_cons,List.sum_nil]; omega)
      have outputFits (out : RowResult D) (visible : rest.1=some out) :
          (a.paid+out.1.2+(selectResult a out).2).size≤B := by
        let s := ChargedCutSelection.select (a.mask,0) (out.1.1,0)
        let answer : RowResult D := ((s.1,a.paid+out.1.2+s.2),out.2)
        have whole : before.1=some answer := by
          rw [original]
          simp only [chosen,visible,selectResult,answer,s]
        exact returned answer (Option.mem_def.mpr whole)
      have tailFits : ∀ out ∈ rest.1, out.1.2.size≤B := by
        intro out present
        apply (Nat.size_le_size ?_).trans (outputFits out (Option.mem_def.mp present))
        omega
      have prior : next.2≤ys.length*rowWorkBudget n B+1 := ih a.suffix tailFee tailFits
      have same : measured.1=chosen := by
        unfold measured chosen
        cases rest.1 with
        | none => rfl
        | some result => exact selectResultWithControl_reference a result
      have selection : measured.2 ≤ selectedRowBudget n B := by
        unfold measured
        cases visible : rest.1 with
        | none => exact Nat.zero_le _
        | some out =>
          have one : (selectResult a out).2.size≤B := by simpa only [chosen,visible] using headFee
          exact selectResultWithControl_paid a out one (outputFits out visible)
      have amount := CachedScalarRead.sum_paid fees (fits (Nat.le_refl _))
      simp only [fees,List.length_cons,List.length_nil] at amount
      simp only [chooseRowsWithSelectionWork,show (round T ⟨D.adjacency,y,costs⟩ tape).1=some a from h,
        chooseRowsWithSelectionWork_reference]
      change next.2+measured.2+(CachedScalarRead.sumMeasured [first.2,rest.2,measured.1.2,4]).2+8≤_
      rw [same,List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold rowWorkBudget at prior ⊢
      omega

theorem chooseRows_value {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    (chooseRowsWith D costs round T rows tape).1 =
      PhysicalVertexSampling.chooseRowsWith D costs (fun T input tape => (round T input tape).1) T rows tape := by
  induction rows generalizing tape with
  | nil => rfl
  | cons y ys ih =>
      simp only [chooseRowsWith,PhysicalVertexSampling.chooseRowsWith,Read.bind_value]
      cases h : (round T ⟨D.adjacency,y,costs⟩ tape).1 with
      | none => rfl
      | some a =>
          simp only [Option.bind_some,← ih]
          cases tail : (chooseRowsWith D costs round T ys a.suffix).1 with
          | none => rfl
          | some pair =>
              rcases pair with ⟨⟨best,paid⟩,rest⟩
              simp only [selectResult,Option.bind_some,Option.map_some]
              rw [score_adds a.mask a.paid paid best]

private theorem select_paid {n B : ℕ} {D : BinaryFractionalGuesses.Input n}
    (a : Result n) (tail : RowResult D) (positive : 1 ≤ B)
    (cost : ∀ i, StoredBounded (get D.costs i) B)
    (bounded : ∀ s ∈ tail.1.1, StoredBounded s.price (n*(B+1)+1)) :
    (∀ r, (selectResult a tail).1=some r → ∀ s ∈ r.1.1, StoredBounded s.price (n*(B+1)+1)) ∧
      (selectResult a tail).2 ≤ ChargedCutSelection.rowBound n B 0 := by
  let scored := BinaryCutPriceSelection.maskScore D.costs a.mask
  let x : ChargedCutSelection.Scored D.costs :=
    ⟨a.mask,scored.1,BinaryCutPriceSelection.maskScore_decodes D.costs a.mask⟩
  obtain ⟨width,fee⟩ := BinaryCutPriceSelection.maskScore_charge D.costs a.mask positive cost
  change StoredBounded x.price (n*(B+1)+1) at width
  change scored.2 ≤ sumBound n B at fee
  rcases tail with ⟨⟨prior,paid⟩,rest⟩
  cases prior with
  | none =>
      constructor
      · intro r done s member
        have same : (some ((some x,a.paid+paid+(0+0+scored.2+10)),rest) : Option (RowResult D))=some r := done
        rw [← Option.some.inj same] at member
        exact (Option.mem_some_iff.mp member).symm ▸ width
      · change 0+0+scored.2+10 ≤ _
        unfold ChargedCutSelection.rowBound
        omega
  | some y =>
      have kept := bounded y (by simp)
      let compare := BinaryRational.le x.price y.price
      have cmp : compare.2 ≤ 2048*(n*(B+1)+2)^2 := le_charge width kept
      constructor
      · intro r done s member
        let chosen := if compare.1 then x else y
        have same : (some ((some chosen,a.paid+paid+(0+0+scored.2+10+compare.2)),rest) :
            Option (RowResult D))=some r := done
        rw [← Option.some.inj same] at member
        have stored : StoredBounded chosen.price (n*(B+1)+1) := by
          unfold chosen
          split
          · exact width
          · exact kept
        exact (Option.mem_some_iff.mp member).symm ▸ stored
      · change 0+0+scored.2+10+compare.2 ≤ _
        unfold ChargedCutSelection.rowBound
        omega

theorem chooseRows_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T budget : ℕ)
    (positive : 1 ≤ B) (cost : ∀ i, StoredBounded (get D.costs i) B)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (bound : ∀ y ∈ rows, ∀ tape, (round T ⟨D.adjacency,y,costs⟩ tape).2 ≤ budget) :
    let r := chooseRowsWith D costs round T rows tape
    (∀ a, r.1=some a → ∀ s ∈ a.1.1, StoredBounded s.price (n*(B+1)+1)) ∧
      r.2 ≤ rows.length*(budget+ChargedCutSelection.rowBound n B 0+4)+1 := by
  induction rows generalizing tape with
  | nil => simp [chooseRowsWith]
  | cons y ys ih =>
      let head := round T ⟨D.adjacency,y,costs⟩ tape
      let tail (a : Result n) := chooseRowsWith D costs round T ys a.suffix
      let run : Read (RowResult D) := head >>= fun a => tail a >>= selectResult a
      change (∀ a, run.1=some a → _) ∧ run.2+4 ≤ _
      have recursive (a : Result n) := ih a.suffix (fun y mem => bound y (List.mem_cons_of_mem _ mem))
      constructor
      · intro answer done s member
        change (head >>= fun a => tail a >>= selectResult a).1=some answer at done
        rw [Read.bind_value] at done
        cases first : head.1 with
        | none => simp [first] at done
        | some a =>
            simp only [first,Option.bind_some,Read.bind_value] at done
            cases later : (tail a).1 with
            | none => simp [later] at done
            | some rest =>
                simp only [later,Option.bind_some] at done
                exact (select_paid a rest positive cost ((recursive a).1 rest later)).1 answer done s member
      · have paid : run.2 ≤ budget+(ys.length*(budget+ChargedCutSelection.rowBound n B 0+4)+1+
            ChargedCutSelection.rowBound n B 0) := by
          apply Read.bind_bound (bound y List.mem_cons_self tape)
          intro a _
          apply Read.bind_bound (recursive a).2
          intro rest valid
          exact (select_paid a rest positive cost ((recursive a).1 rest valid)).2
        apply (Nat.add_le_add_right paid 4).trans_eq
        rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        ac_rfl

def fromPlanWith {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) : PhysicalCoverReader.Plan n → Bits → Read ((Output n × ℕ) × Bits)
  | .invalid,tape => (some ((.invalid,4*n+10),tape),4*n+10)
  | .infeasible d,tape => (some ((.infeasible d,4*n+10),tape),4*n+10)
  | .zero mask,tape => (some ((.cut mask,4*n+10),tape),4*n+10)
  | .covers rows,tape =>
      let choice := chooseRowsWith D costs round T rows tape
      (choice.1.map (fun (best,rest) => (((ChargedCutSelection.result best).elim .invalid .cut,best.2+4*n+10),rest)),
        choice.2+4*n+10)

private theorem chooseRows_result_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (paid : ∀ input bits out, (round T input bits).1=some out → out.paid ≤ (round T input bits).2)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) {out : RowResult D}
    (reached : (chooseRowsWith D costs round T rows tape).1=some out) :
    out.1.2 ≤ (chooseRowsWith D costs round T rows tape).2 := by
  induction rows generalizing tape out with
  | nil =>
    obtain rfl := Option.some.inj reached
    exact le_rfl
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    have branch := chooseRows_cons D costs round T y ys tape
    rw [branch] at reached ⊢
    cases arrived : first.1 with
    | none =>
      dsimp only [first] at arrived
      simp only [arrived,reduceCtorEq] at reached
    | some head =>
      let tail := chooseRowsWith D costs round T ys head.suffix
      have prior := paid ⟨D.adjacency,y,costs⟩ tape head arrived
      dsimp only [first] at arrived
      simp only [arrived] at reached ⊢
      cases later : tail.1 with
      | none =>
        dsimp only [tail] at later
        simp only [later,Read.failure,reduceCtorEq] at reached
      | some rest =>
        have remaining := ih head.suffix later
        dsimp only [tail] at later
        simp only [later,selectResult,Option.some.injEq] at reached
        obtain rfl := reached
        simp only [selectResult]
        omega

theorem fromPlan_result_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (paid : ∀ input bits out, (round T input bits).1=some out → out.paid ≤ (round T input bits).2)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) {out : (Output n × ℕ) × Bits}
    (reached : (fromPlanWith D costs round T plan tape).1=some out) :
    out.1.2 ≤ (fromPlanWith D costs round T plan tape).2 := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    obtain rfl := Option.some.inj reached
    exact le_rfl
  | covers rows =>
    obtain ⟨prior,read,rfl⟩ := Option.map_eq_some_iff.mp reached
    exact Nat.add_le_add_right (Nat.add_le_add_right (chooseRows_result_paid D costs round T paid rows tape read) (4*n)) 10

def fromPlanWithSelectionWork {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read ((Output n × ℕ) × Bits) × ℕ :=
  match plan with
  | .covers rows =>
    let choice := chooseRowsWithSelectionWork D costs round T rows tape
    let overhead := 4*n+10
    let billed := CachedScalarRead.sumMeasured [choice.1.2,4*n,10]
    match choice.1.1 with
    | none => ((none,billed.1),choice.2+billed.2+4)
    | some (best,rest) =>
      let charge := BinaryNaturalOperations.add best.2 overhead
      ((some (((ChargedCutSelection.result best).elim .invalid .cut,charge.1),rest),billed.1),
        choice.2+billed.2+charge.2+8)
  | _ => (fromPlanWith D costs round T plan tape,0)

theorem fromPlanWithSelectionWork_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    (fromPlanWithSelectionWork D costs round T plan tape).1=fromPlanWith D costs round T plan tape := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers rows =>
    simp only [fromPlanWithSelectionWork,fromPlanWith,chooseRowsWithSelectionWork_reference]
    cases (chooseRowsWith D costs round T rows tape).1 with
    | none => simp only [Option.map_none,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,
        Nat.add_zero,Nat.add_assoc]
    | some out =>
      obtain ⟨best,rest⟩ := out
      simp only [Option.map_some,BinaryNaturalOperations.add_value,CachedScalarRead.sum_value,List.sum_cons,
        List.sum_nil,Nat.add_zero,Nat.add_assoc]

def planWorkBudget {R : Type*} [Semiring R] (n count B : R) : R :=
  count*rowWorkBudget n B+3*(96*(B+2)^2+4)+BinaryRawRational.budget B+14

theorem planWorkBudget_mono {n count B n' count' B' : ℕ}
    (dimensions : n≤n') (rows : count≤count') (width : B≤B') :
    planWorkBudget n count B ≤ planWorkBudget n' count' B' := by
  unfold planWorkBudget rowWorkBudget selectedRowBudget ChargedCutSelection.rowSelectionBudget
    BinaryRawRational.budget
  gcongr
  exact BinaryCutPriceSelection.fieldControlBudget_mono dimensions

open Polynomial in
theorem planWorkBudget_eval (n count B : Polynomial ℕ) (x : ℕ) :
    (planWorkBudget n count B).eval x=planWorkBudget (n.eval x) (count.eval x) (B.eval x) := by
  simp only [planWorkBudget,rowWorkBudget,selectedRowBudget,ChargedCutSelection.rowSelectionBudget,
    BinaryCutPriceSelection.fieldControlBudget_eval,BinaryRawRational.budget,eval_add,eval_mul,eval_pow,eval_ofNat]

theorem fromPlanWithSelectionWork_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (paid : (fromPlanWith D costs round T plan tape).2.size≤B)
    (returned : ∀ out ∈ (fromPlanWith D costs round T plan tape).1, out.1.2.size≤B) :
    (fromPlanWithSelectionWork D costs round T plan tape).2≤
      planWorkBudget n (ChargedPhysicalVertexSolver.rowsCount plan) B := by
  cases plan with
  | invalid | infeasible _ | zero _ => exact Nat.zero_le _
  | covers rows =>
    let old := chooseRowsWith D costs round T rows tape
    let actual := chooseRowsWithSelectionWork D costs round T rows tape
    let overhead := 4*n+10
    let amounts := [old.2,4*n,10]
    have billed : amounts.sum.size≤B := by
      simpa only [amounts,fromPlanWith,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using paid
    have previous : old.2.size≤B :=
      (Nat.size_le_size (show old.2≤amounts.sum by simp [amounts])).trans billed
    have exposed (result : RowResult D) (ready : old.1=some result) : (result.1.2+overhead).size≤B := by
      let out : (Output n × ℕ) × Bits :=
        (((ChargedCutSelection.result result.1).elim .invalid .cut,result.1.2+overhead),result.2)
      have found : (fromPlanWith D costs round T (.covers rows) tape).1=some out := by
        simp only [fromPlanWith,show (chooseRowsWith D costs round T rows tape).1=some result from ready,
          Option.map_some,out,overhead,Nat.add_assoc]
      exact returned out (Option.mem_def.mpr found)
    have rowValues : ∀ result ∈ old.1, result.1.2.size≤B := fun result ready =>
      (Nat.size_le_size (Nat.le_add_right _ _)).trans (exposed result (Option.mem_def.mp ready))
    have rowWork : actual.2≤rows.length*rowWorkBudget n B+1 :=
      chooseRowsWithSelectionWork_paid D costs round T rows tape previous rowValues
    have sum := CachedScalarRead.sum_paid amounts billed
    simp only [amounts,List.length_cons,List.length_nil] at sum
    simp only [fromPlanWithSelectionWork,chooseRowsWithSelectionWork_reference,ChargedPhysicalVertexSolver.rowsCount]
    cases ready : old.1 with
    | none =>
      change actual.2+(CachedScalarRead.sumMeasured [old.2,4*n,10]).2+4≤_
      unfold planWorkBudget
      omega
    | some result =>
      obtain ⟨best,rest⟩ := result
      have total := exposed (best,rest) ready
      have b : best.2.size≤B := (Nat.size_le_size (Nat.le_add_right _ _)).trans total
      have d : overhead.size≤B := (Nat.size_le_size (Nat.le_add_left _ _)).trans total
      have extra := BinaryNaturalOperations.add_paid b d
      change actual.2+(CachedScalarRead.sumMeasured [old.2,4*n,10]).2+
        (BinaryNaturalOperations.add best.2 overhead).2+8≤_
      unfold planWorkBudget
      omega

theorem fromPlan_value {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    (fromPlanWith D costs round T plan tape).1 =
      PhysicalVertexSampling.fromPlanWith D costs (fun T input tape => (round T input tape).1) T plan tape := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers _ => simp only [fromPlanWith,PhysicalVertexSampling.fromPlanWith,chooseRows_value]

theorem fromPlan_paid {n B : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T budget : ℕ)
    (positive : 1 ≤ B) (cost : ∀ i, StoredBounded (get D.costs i) B)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (bound : ∀ rows, plan=.covers rows → ∀ y ∈ rows, ∀ tape,
      (round T ⟨D.adjacency,y,costs⟩ tape).2 ≤ budget) :
    (fromPlanWith D costs round T plan tape).2 ≤
      ChargedPhysicalVertexSolver.rowsCount plan*(budget+ChargedCutSelection.rowBound n B 0+4)+4*n+11 := by
  cases plan with
  | invalid | infeasible _ | zero _ => simp [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
  | covers rows =>
      have paid := (chooseRows_paid D costs round T budget positive cost rows tape (bound rows rfl)).2
      simp only [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
      omega

/-- The continuation sees the same paid result. Only the work returned by
reached branches can increase. -/
theorem bind_extra {A B : Type} {a b : Read A} {f g : A → Read B} {d e : ℕ}
    (same : b.1=a.1) (extra : b.2 ≤ a.2+d)
    (later : ∀ x, a.1=some x → (g x).2 ≤ (f x).2+e) :
    (b >>= g).2 ≤ (a >>= f).2+d+e := by
  change (Read.bind b g).2 ≤ (Read.bind a f).2+d+e
  unfold Read.bind
  rw [same]
  cases first : a.1 with
  | none => exact extra.trans (Nat.le_add_right _ _)
  | some x =>
    have tail := later x first
    dsimp only
    omega

theorem chooseRows_extra_on_rows {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ y ∈ rows, ∀ bits, (newer T ⟨D.adjacency,y,costs⟩ bits).2 ≤
      (old T ⟨D.adjacency,y,costs⟩ bits).2+cap) :
    (chooseRowsWith D costs newer T rows tape).2 ≤
      (chooseRowsWith D costs old T rows tape).2+rows.length*cap := by
  have sameRounds : (fun t input bits => (newer t input bits).1) = (fun t input bits => (old t input bits).1) :=
    funext fun t => funext fun i => funext fun bits => same t i bits
  induction rows generalizing tape with
  | nil => simp [chooseRowsWith]
  | cons y ys ih =>
      let a := old T ⟨D.adjacency,y,costs⟩ tape
      let b := newer T ⟨D.adjacency,y,costs⟩ tape
      let prior (h : Result n) := chooseRowsWith D costs old T ys h.suffix
      let current (h : Result n) := chooseRowsWith D costs newer T ys h.suffix
      have nextSame (h : Result n) : (current h).1=(prior h).1 := by
        simp only [current,prior,chooseRows_value,sameRounds]
      have tail (h : Result n) :
          (current h >>= selectResult h).2 ≤ (prior h >>= selectResult h).2+ys.length*cap := by
        have paid : (current h).2 ≤ (prior h).2+ys.length*cap :=
          ih h.suffix (fun q hq bits => extra q (List.mem_cons_of_mem y hq) bits)
        exact (bind_extra (e := 0) (nextSame h) paid (fun _ _ => Nat.le_add_right _ _)).trans_eq (Nat.add_zero _)
      have paid : (b >>= fun h => current h >>= selectResult h).2 ≤
          (a >>= fun h => prior h >>= selectResult h).2+cap+ys.length*cap :=
        bind_extra (same T _ _) (extra y List.mem_cons_self tape) (fun h _ => tail h)
      unfold chooseRowsWith
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      change (b >>= fun h => current h >>= selectResult h).2+4 ≤
        (a >>= fun h => prior h >>= selectResult h).2+4+(ys.length*cap+cap)
      omega

theorem chooseRows_extra {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ input bits, (newer T input bits).2 ≤ (old T input bits).2+cap) :
    (chooseRowsWith D costs newer T rows tape).2 ≤
      (chooseRowsWith D costs old T rows tape).2+rows.length*cap :=
  chooseRows_extra_on_rows D costs old newer T cap rows tape same (fun _ _ bits => extra _ bits)

theorem fromPlan_extra_on_rows {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ rows, plan=.covers rows → ∀ y ∈ rows, ∀ bits,
      (newer T ⟨D.adjacency,y,costs⟩ bits).2 ≤ (old T ⟨D.adjacency,y,costs⟩ bits).2+cap) :
    (fromPlanWith D costs newer T plan tape).2 ≤ (fromPlanWith D costs old T plan tape).2+
      ChargedPhysicalVertexSolver.rowsCount plan*cap := by
  cases plan with
  | invalid | infeasible _ | zero _ => simp [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
  | covers rows =>
    have paid := chooseRows_extra_on_rows D costs old newer T cap rows tape same (extra rows rfl)
    simp only [fromPlanWith,ChargedPhysicalVertexSolver.rowsCount]
    omega

theorem fromPlan_extra {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (old newer : Runner n) (T cap : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (same : ∀ t input bits, (newer t input bits).1=(old t input bits).1)
    (extra : ∀ input bits, (newer T input bits).2 ≤ (old T input bits).2+cap) :
    (fromPlanWith D costs newer T plan tape).2 ≤ (fromPlanWith D costs old T plan tape).2+
      ChargedPhysicalVertexSolver.rowsCount plan*cap :=
  fromPlan_extra_on_rows D costs old newer T cap plan tape same (fun _ _ _ _ bits => extra _ bits)


private abbrev PendingRow (n : ℕ) := Result n × ℕ

private def resumeRow {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (saved : PendingRow n) : Read (RowResult D) × ℕ :=
  let chosen : Read (RowResult D) × ℕ := match later.1.1 with
    | none => (Read.failure,0)
    | some tail => selectResultWithControl saved.1 tail
  let amount := CachedScalarRead.sumMeasured [saved.2,later.1.2,chosen.1.2,4]
  ((chosen.1.1,amount.1),later.2+chosen.2+amount.2+8)

private def descendRows {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → Bits → List (PendingRow n) →
      (Read (RowResult D) × ℕ) × List (PendingRow n)
  | [],tape,stack => (((some ((none,1),tape),1),1),stack)
  | y::ys,tape,stack =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    match first.1 with
    | none =>
      let amount := BinaryNaturalOperations.add first.2 4
      (((none,amount.1),amount.2+4),stack)
    | some answer => descendRows D costs round T ys answer.suffix ((answer,first.2)::stack)

/-- An explicit stack of successful row calls. The walk consumes the tape
forward, then closes the pending rows in the original selection order. -/
def chooseRowsWithFrameStack {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) : Read (RowResult D) × ℕ :=
  let endOfRows := descendRows D costs round T rows tape []
  endOfRows.2.foldl resumeRow endOfRows.1

private theorem descend_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (stack : List (PendingRow n)) :
    let reached := descendRows D costs round T rows tape stack
    reached.2.foldl resumeRow reached.1 =
      stack.foldl resumeRow (chooseRowsWithSelectionWork D costs round T rows tape) := by
  induction rows generalizing tape stack with
  | nil => rfl
  | cons y ys ih =>
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    simp only [descendRows,chooseRowsWithSelectionWork]
    cases found : first.1 with
    | none => rfl
    | some answer =>
      have later := ih answer.suffix ((answer,first.2)::stack)
      dsimp only at later
      exact later

theorem chooseRowsWithFrameStack_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    chooseRowsWithFrameStack D costs round T rows tape=chooseRowsWithSelectionWork D costs round T rows tape :=
  descend_reference D costs round T rows tape []

private theorem descend_frames {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (stack : List (PendingRow n)) :
    (descendRows D costs round T rows tape stack).2.length ≤ stack.length+rows.length := by
  induction rows generalizing tape stack with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [descendRows,List.length_cons]
    let first := round T ⟨D.adjacency,y,costs⟩ tape
    cases found : first.1 with
    | none => exact Nat.le_add_right _ _
    | some answer =>
      have after := ih answer.suffix ((answer,first.2)::stack)
      simp only [List.length_cons] at after
      exact after.trans_eq (by omega)

theorem frameStack_bound {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    (descendRows D costs round T rows tape []).2.length ≤ rows.length := by
  simpa only [List.length_nil,Nat.zero_add] using descend_frames D costs round T rows tape []


open EncodedArrayStorage in
def rowFrameCode {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) : List (Instruction Unit) :=
  EncodedFrameStack.trace (descendRows D costs round T rows tape []).2

open EncodedArrayStorage in
theorem rowFrameCode_bounds {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    let code := rowFrameCode D costs round T rows tape
    fresh code≤2*rows.length ∧ code.length≤8*rows.length := by
  obtain ⟨work,space⟩ := EncodedFrameStack.counts (descendRows D costs round T rows tape []).2
  have count := frameStack_bound D costs round T rows tape
  unfold rowFrameCode
  exact ⟨space.trans_le (Nat.mul_le_mul_left _ count),work.trans_le (Nat.mul_le_mul_left _ count)⟩

private def finishFrameRows {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D) × ℕ) : Read ((Output n × ℕ) × Bits) × ℕ :=
  let overhead := 4*n+10
  let billed := CachedScalarRead.sumMeasured [choice.1.2,4*n,10]
  match choice.1.1 with
  | none => ((none,billed.1),choice.2+billed.2+4)
  | some (best,rest) =>
    let charge := BinaryNaturalOperations.add best.2 overhead
    ((some (((ChargedCutSelection.result best).elim .invalid .cut,charge.1),rest),billed.1),
      choice.2+billed.2+charge.2+8)

def fromPlanWithFrameStack {n : ℕ} (D : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read ((Output n × ℕ) × Bits) × ℕ :=
  match plan with
  | .covers rows => finishFrameRows (chooseRowsWithFrameStack D costs round T rows tape)
  | _ => (fromPlanWith D costs round T plan tape,0)

theorem fromPlanWithFrameStack_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    fromPlanWithFrameStack D costs round T plan tape=fromPlanWithSelectionWork D costs round T plan tape := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers rows =>
    simp only [fromPlanWithFrameStack,finishFrameRows,fromPlanWithSelectionWork,chooseRowsWithFrameStack_reference]

private def frameWord {n : ℕ} (saved : PendingRow n) : AddressedRowFrameWords.Frame n :=
  ⟨saved.1.mask, saved.1.paid, saved.2⟩

private def resumeFrame {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (frame : AddressedRowFrameWords.Frame n) : Read (RowResult D) × ℕ :=
  resumeRow later (⟨frame.mask, [], frame.paid⟩, frame.fee)

private theorem resumeFrame_exact {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (saved : PendingRow n) : resumeFrame later (frameWord saved) = resumeRow later saved := by
  unfold resumeFrame resumeRow
  cases later.1.1 <;> rfl

private theorem resumeRow_fees {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (saved : PendingRow n) :
    saved.2 ≤ (resumeRow later saved).1.2 ∧ later.1.2 ≤ (resumeRow later saved).1.2 := by
  simp only [resumeRow, CachedScalarRead.sum_value, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem saved_fee_le {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D) × ℕ) (stack : List (PendingRow n)) :
    later.1.2 ≤ (stack.foldl resumeRow later).1.2 ∧
      ∀ saved ∈ stack, saved.2 ≤ (stack.foldl resumeRow later).1.2 := by
  induction stack generalizing later with
  | nil => simp
  | cons head rest ih =>
    have fees := resumeRow_fees later head
    have subsequent := ih (resumeRow later head)
    refine ⟨fees.2.trans subsequent.1, fun saved member => ?_⟩
    rcases List.mem_cons.mp member with rfl | other
    · exact fees.1.trans subsequent.1
    · exact subsequent.2 saved other

private theorem reached_paid {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (stack : List (PendingRow n))
    (owned : ∀ saved ∈ stack, saved.1.paid ≤ saved.2)
    (accounted : ∀ y ∈ rows, ∀ bits out, (round T ⟨D.adjacency, y, costs⟩ bits).1 = some out →
      out.paid ≤ (round T ⟨D.adjacency, y, costs⟩ bits).2) :
    ∀ saved ∈ (descendRows D costs round T rows tape stack).2, saved.1.paid ≤ saved.2 := by
  induction rows generalizing tape stack with
  | nil => exact owned
  | cons y ys ih =>
    simp only [descendRows]
    let current := round T ⟨D.adjacency, y, costs⟩ tape
    cases found : current.1 with
    | none => exact owned
    | some out =>
      apply ih out.suffix ((out,current.2)::stack)
      · intro saved member
        rcases List.mem_cons.mp member with rfl | earlier
        · exact accounted y (List.mem_cons_self ..) tape out found
        · exact owned _ earlier
      · exact fun row member => accounted row (List.mem_cons_of_mem _ member)

/-- Move just the masks and fees of reached frames through the addressed
word store before resuming. Each row receives the original unread tape. -/
def chooseRowsWithAddressedFrames {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) : Option ((Read (RowResult D) × ℕ) × ℕ) := do
  let reached := descendRows D costs round T rows tape []
  let (frames, work) ← BinaryRowFrameCodec.run (reached.2.map frameWord)
  pure (frames.foldl resumeFrame reached.1, work)

theorem chooseRowsWithAddressedFrames_spec {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (accounted : ∀ y ∈ rows, ∀ bits out, (round T ⟨D.adjacency, y, costs⟩ bits).1 = some out →
      out.paid ≤ (round T ⟨D.adjacency, y, costs⟩ bits).2) :
    let reference := chooseRowsWithFrameStack D costs round T rows tape
    ∃ work ≤ BinaryRowFrameCodec.runBudget n rows.length reference.1.2.size,
      chooseRowsWithAddressedFrames D costs round T rows tape = some (reference, work) := by
  let reached := descendRows D costs round T rows tape []
  let reference := reached.2.foldl resumeRow reached.1
  have fees := (saved_fee_le reached.1 reached.2).2
  have recorded := reached_paid D costs round T rows tape [] (by simp) accounted
  have fits : ∀ stored ∈ reached.2.map frameWord, stored.paid.size ≤ reference.1.2.size ∧
      stored.fee.size ≤ reference.1.2.size := by
    intro stored member
    obtain ⟨saved, inStack, rfl⟩ := List.mem_map.mp member
    have maximum : saved.2 ≤ reference.1.2 := fees saved inStack
    exact ⟨Nat.size_le_size ((recorded saved inStack).trans maximum), Nat.size_le_size maximum⟩
  obtain ⟨work, paid, saved⟩ := BinaryRowFrameCodec.run_spec (reached.2.map frameWord) fits
  have count := frameStack_bound D costs round T rows tape
  rw [List.length_map] at paid
  refine ⟨work, paid.trans (BinaryRowFrameCodec.runBudget_count_mono _ _ count), ?_⟩
  change (BinaryRowFrameCodec.run (reached.2.map frameWord)).bind
    (fun (frames, work) => some (frames.foldl resumeFrame reached.1, work)) = some (reference, work)
  rw [saved]
  change some ((reached.2.map frameWord).foldl resumeFrame reached.1, work) = _
  simp only [List.foldl_map, resumeFrame_exact, reference]

private theorem finishFrameRows_fee {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D) × ℕ) : choice.1.2 ≤ (finishFrameRows choice).1.2 := by
  cases found : choice.1.1 <;>
    simp only [finishFrameRows, found, CachedScalarRead.sum_value, List.sum_cons, List.sum_nil, Nat.add_zero] <;>
    omega

/-- Use addressed frame storage in the reached cover plan and retain the
logical sample result. Charge the frame transport to measured work. -/
def fromPlanWithAddressedStack {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read ((Output n × ℕ) × Bits) × ℕ :=
  match plan with
  | .covers rows =>
    match chooseRowsWithAddressedFrames D costs round T rows tape with
    | some (choice, work) =>
      let result := finishFrameRows choice
      (result.1, result.2+work)
    | none => fromPlanWithFrameStack D costs round T plan tape
  | _ => fromPlanWithFrameStack D costs round T plan tape

theorem fromPlanWithAddressedStack_refines {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (accounted : ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
      (round T ⟨D.adjacency, y, costs⟩ bits).1 = some out →
        out.paid ≤ (round T ⟨D.adjacency, y, costs⟩ bits).2) :
    let prior := fromPlanWithFrameStack D costs round T plan tape
    ∃ work ≤ BinaryRowFrameCodec.runBudget n (ChargedPhysicalVertexSolver.rowsCount plan) prior.1.2.size,
      fromPlanWithAddressedStack D costs round T plan tape = (prior.1, prior.2+work) := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    exact ⟨0, Nat.zero_le _, by simp [fromPlanWithAddressedStack]⟩
  | covers rows =>
    obtain ⟨work, paid, completed⟩ :=
      chooseRowsWithAddressedFrames_spec D costs round T rows tape (accounted rows rfl)
    let selected := chooseRowsWithFrameStack D costs round T rows tape
    have width := Nat.size_le_size (finishFrameRows_fee selected)
    refine ⟨work, paid.trans (BinaryRowFrameCodec.runBudget_width_mono n rows.length width), ?_⟩
    simp only [fromPlanWithAddressedStack, completed, fromPlanWithFrameStack]

private theorem descendRows_append {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) (head tail : List (PendingRow n)) :
    (descendRows D costs round T rows tape (head++tail)).2 =
      (descendRows D costs round T rows tape head).2++tail := by
  induction rows generalizing tape head with
  | nil => rfl
  | cons row rows ih =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    simp only [descendRows]
    cases found : first.1 with
    | none => rfl
    | some answer => exact ih answer.suffix ((answer,first.2)::head)

private structure StoredLiveRows {n : ℕ} (D : BinaryFractionalGuesses.Input n) where
  choice : Read (RowResult D) × ℕ
  arena : AddressedLiveSampleStore.Arena
  work : ℕ

private abbrev CloseRow {n : ℕ} (D : BinaryFractionalGuesses.Input n) :=
  (Read (RowResult D) × ℕ) → AddressedRowFrameWords.Frame n → Read (RowResult D) × ℕ

private def chooseRowsUsing {n : ℕ} (D : BinaryFractionalGuesses.Input n) (close : CloseRow D)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → Bits → Read (RowResult D)×ℕ
  | [],tape => ((some ((none,1),tape),1),1)
  | row::rows,tape =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    match first.1 with
    | none =>
      let fee := BinaryNaturalOperations.add first.2 4
      ((none,fee.1),fee.2+4)
    | some answer =>
      close (chooseRowsUsing D close costs round T rows answer.suffix) (frameWord (answer,first.2))

private theorem chooseRowsUsing_reference {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits) :
    chooseRowsUsing D resumeFrame costs round T rows tape = chooseRowsWithSelectionWork D costs round T rows tape := by
  induction rows generalizing tape with
  | nil => rfl
  | cons row rows ih =>
    cases reached : (round T ⟨D.adjacency,row,costs⟩ tape).1 with
    | none => simp only [chooseRowsUsing,chooseRowsWithSelectionWork,reached]
    | some answer => simp only [chooseRowsUsing,chooseRowsWithSelectionWork,reached,ih,resumeFrame_exact,resumeRow]

private def readStoredRow {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (close : CloseRow D) (key suffix : Bits) (spent : ℕ) (later : StoredLiveRows D) : Option (StoredLiveRows D) :=
  let loaded := AddressedLiveSampleLoad.loadWord later.arena key suffix
  loaded.1.bind fun (bytes,returned) =>
    let decoded := BinaryRowFrameCodec.read n bytes
    decoded.1.map fun frame =>
      ⟨close later.choice frame,returned,spent+later.work+loaded.2+decoded.2+8⟩

private def storeLiveRowsUsing {n : ℕ} (D : BinaryFractionalGuesses.Input n) (close : CloseRow D)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → ℕ → AddressedLiveSampleStore.Arena → Bits → Option (StoredLiveRows D)
  | [],_,arena,tape => some ⟨((some ((none,1),tape),1),1),arena,0⟩
  | row::rows,index,arena,tape =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    match first.1 with
    | none =>
      let fee := BinaryNaturalOperations.add first.2 4
      some ⟨((none,fee.1),fee.2+4),arena,0⟩
    | some answer =>
      let key := DirectNaturalView.encode index
      let payload := BinaryRowFrameCodec.write (frameWord (answer,first.2))
      let saved := AddressedLiveSampleStore.saveWord arena key.1 payload answer.suffix
      saved.1.bind fun next =>
        (storeLiveRowsUsing D close costs round T rows (index+1) next answer.suffix).bind
          (readStoredRow close key.1 answer.suffix (key.2+saved.2))

private def storeLiveRows {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) :
    List (FractionalCoverRawCore.RawRow n) → ℕ → AddressedLiveSampleStore.Arena → Bits → Option (StoredLiveRows D) :=
  storeLiveRowsUsing D resumeFrame costs round T

def liveRowSpan {R : Type*} [Semiring R] (n D B : R) : R :=
  10*D+2*AddressedRowFrameWords.width n B+10

private def rowExecutionBudget {R : Type*} [Semiring R] (controls H steps : R) : R :=
  let rate := controls+16+128
  rate*steps*((H+1)+H+2*steps+1)^2+rate*((H+1)+steps+1)*(H+steps+1)

private def rowWriteBudget {R : Type*} [Semiring R] (n D B H W : R) : R :=
  let steps := 49*D+36
  let width := AddressedRowFrameWords.width n B
  BinaryRowFrameCodec.budget n B+64*H^3+8*D+17+rowExecutionBudget 103 H steps+
    (steps+1)*(103+16+4)+width+BinaryRawRational.budget W+4

private def rowReadBudget {R : Type*} [Semiring R] (n D B H : R) : R :=
  let width := AddressedRowFrameWords.width n B
  let steps := 7*D+4*width+6
  64*H^3+8*D+13+rowExecutionBudget 19 H steps+
    2*(steps+1)+4*width+8+BinaryRowFrameCodec.budget n B

def liveRowBudget {R : Type*} [Semiring R] (n D B H W : R) : R :=
  16*(D+1)^2+rowWriteBudget n D B H W+rowReadBudget n D B H+8

set_option maxHeartbeats 2800000 in
private theorem storeLiveRowsUsing_spec {n B D H W : ℕ} (input : BinaryFractionalGuesses.Input n)
    (close : CloseRow input)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (fits : ∀ saved ∈ (descendRows input costs round T rows tape []).2,
      saved.1.paid.size ≤ B ∧ saved.2.size ≤ B)
    (represented : arena.Represents logical) (range : index+rows.length ≤ value logical.next)
    (indices : index+rows.length ≤ D) (extent : logical.next.length ≤ D)
    (heapRoom : arena.memory.heap.length+rows.length*liveRowSpan n D B ≤ H)
    (wordRoom : arena.payloadTotal+rows.length*AddressedRowFrameWords.width n B ≤ W) :
    ∃ (result : StoredLiveRows input) (returned : BinaryPayloadTrie.Store),
      storeLiveRowsUsing input close costs round T rows index arena tape = some result ∧
      result.choice = chooseRowsUsing input close costs round T rows tape ∧
      result.arena.Represents returned ∧ returned.next = logical.next ∧
      Extends arena.memory.heap result.arena.memory.heap ∧
      result.arena.memory.heap.length ≤ arena.memory.heap.length+rows.length*liveRowSpan n D B ∧
      result.arena.payloadTotal ≤ arena.payloadTotal+rows.length*AddressedRowFrameWords.width n B ∧
      result.work ≤ rows.length*liveRowBudget n D B H W ∧
      ∀ query, value query < index ∨ index+rows.length ≤ value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  induction rows generalizing index arena logical tape with
  | nil => exact ⟨_,logical,rfl,rfl,represented,rfl,Extends.refl _,by simp,by simp,by simp,fun _ _ => rfl⟩
  | cons row rows ih =>
    let first := round T ⟨input.adjacency,row,costs⟩ tape
    cases reached : first.1 with
    | none =>
      let fee := BinaryNaturalOperations.add first.2 4
      refine ⟨⟨((none,fee.1),fee.2+4),arena,0⟩,logical,?_,?_,represented,rfl,Extends.refl _,
        Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.zero_le _,fun _ _ => rfl⟩
      · simp only [storeLiveRowsUsing,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = none from reached,fee]
        rfl
      · simp only [chooseRowsUsing,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = none from reached,
          fee]
        rfl
    | some answer =>
      let pending : PendingRow n := (answer,first.2)
      let frame := frameWord pending
      let key := DirectNaturalView.encode index
      let encoded := BinaryRowFrameCodec.write frame
      let P := AddressedRowFrameWords.width n B
      let span := liveRowSpan n D B
      have spanEq : span = 10*D+2*P+10 := rfl
      have stack : (descendRows input costs round T (row::rows) tape []).2 =
          (descendRows input costs round T rows answer.suffix []).2++[pending] := by
        change (match first.1 with
          | none => _
          | some answer => descendRows input costs round T rows answer.suffix [(answer,first.2)]).2 = _
        rw [reached]
        exact descendRows_append input costs round T rows answer.suffix [] [pending]
      rw [stack] at fits
      have tailFits : ∀ saved ∈ (descendRows input costs round T rows answer.suffix []).2,
          saved.1.paid.size ≤ B ∧ saved.2.size ≤ B :=
        fun _ member => fits _ (List.mem_append_left _ member)
      obtain ⟨firstFee,secondFee⟩ := fits pending (List.mem_append_right _ (List.mem_singleton_self pending))
      obtain ⟨serialized,encodedPaid⟩ := BinaryRowFrameCodec.write_spec frame firstFee secondFee
      have wordWidth : encoded.1.length ≤ P := by
        change (BinaryRowFrameCodec.write frame).1.length ≤ _
        rw [serialized]
        exact AddressedRowFrameWords.encode_width frame firstFee secondFee
      have keyValue : value key.1 = index := by
        simp only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,value_bits]
      simp only [List.length_cons] at range indices
      have keySize : index.size ≤ D := (BinaryNaturalOperations.size_le_self _).trans (by omega)
      have keyWidth : key.1.length ≤ D := by
        simpa only [key,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using keySize
      have keyPaid : key.2 ≤ 16*(D+1)^2 := by
        change (DirectNaturalView.encode index).2 ≤ _
        rw [DirectNaturalView.encode_eq]
        exact (BinaryNaturalView.encode_paid index).trans (by gcongr)
      have keyRange : value key.1 < value logical.next := by rw [keyValue]; omega
      obtain ⟨next,updated,stored,tracks,agrees,writeExtension,writeSize,writeWords,savePaid⟩ :=
        AddressedLiveSampleStore.saveWord_spec represented key.1 encoded answer.suffix keyRange extent keyWidth wordWidth
      rw [BinaryPayloadTrie.write_value,ite_eq_left keyRange,Option.some.injEq] at agrees
      subst updated
      let updated : BinaryPayloadTrie.Store := ⟨logical.next,logical.tree.insert (trim key.1).1 encoded.1⟩
      change arena.memory.heap.length+(rows.length+1)*span ≤ H at heapRoom
      change arena.payloadTotal+(rows.length+1)*P ≤ W at wordRoom
      change next.memory.heap.length ≤ arena.memory.heap.length+2*D+2*P+3+6*D+6 at writeSize
      change next.payloadTotal ≤ arena.payloadTotal+P at writeWords
      rw [Nat.succ_mul] at heapRoom wordRoom
      have nextRange : index+1+rows.length ≤ value updated.next := by change _ ≤ value logical.next; omega
      have nextHeap : next.memory.heap.length+rows.length*span ≤ H := by omega
      have nextWords : next.payloadTotal+rows.length*P ≤ W := by omega
      obtain ⟨later,after,descended,choice,representedAfter,retained,laterExtension,heapSize,wordsSize,laterPaid,untouched⟩ :=
        ih (index+1) next updated answer.suffix tailFits tracks nextRange (by omega) extent nextHeap nextWords
      have slot : (BinaryPayloadTrie.read after key.1).1 = some encoded.1 := by
        rw [untouched key.1 (Or.inl (by rw [keyValue]; omega)),BinaryPayloadTrie.read_key]
        change (logical.tree.insert (trim key.1).1 encoded.1).lookup (trim key.1).1 = _
        rw [BinaryPayloadTrie.Tree.lookup_insert,ite_eq_left rfl]
      obtain ⟨final,loaded,representedFinal,readExtension,readSize,readWords,loadPaid⟩ :=
        AddressedLiveSampleLoad.loadWord_spec representedAfter key.1 encoded.1 answer.suffix keyWidth slot wordWidth
      have bytes : encoded.1 = AddressedRowFrameWords.encode frame := serialized
      have decode := BinaryRowFrameCodec.read_spec frame firstFee secondFee
      rw [← bytes] at decode
      change later.arena.memory.heap.length ≤ next.memory.heap.length+rows.length*span at heapSize
      change later.arena.payloadTotal ≤ next.payloadTotal+rows.length*P at wordsSize
      change final.memory.heap.length ≤ later.arena.memory.heap.length+2*D+1 at readSize
      have beforeWrite : arena.memory.heap.length+2*D+2*P+3 ≤ H := by omega
      have beforeRead : later.arena.memory.heap.length+2*D+1 ≤ H := by omega
      have countedWords : arena.payloadTotal+P ≤ W := by omega
      have saveLimit := savePaid.trans (show _ ≤ rowWriteBudget n D B H W from by
        unfold rowWriteBudget rowExecutionBudget BinaryRawRational.budget
          ImmutableReferenceTerminal.completeBound ImmutableReferenceSimulation.runBound
          ImmutableReferenceSimulation.stepBound ImmutableReferenceSimulation.controlCost GuardedReferenceExecution.guardCost
        dsimp only
        gcongr
        rfl)
      have loadLimit := (Nat.add_le_add loadPaid decode.2).trans (show _ ≤ rowReadBudget n D B H from by
        change rowReadBudget n D B (later.arena.memory.heap.length+2*D+1) ≤ _
        unfold rowReadBudget rowExecutionBudget
        dsimp only
        gcongr)
      let work := key.2+(AddressedLiveSampleStore.saveWord arena key.1 encoded answer.suffix).2+later.work+
        (AddressedLiveSampleLoad.loadWord later.arena key.1 answer.suffix).2+(BinaryRowFrameCodec.read n encoded.1).2+8
      refine ⟨⟨close later.choice frame,final,work⟩,after,?_,?_,representedFinal,retained,
        writeExtension.trans (laterExtension.trans readExtension),?_,?_,?_,?_⟩
      · simp only [storeLiveRowsUsing,
          show (round T ⟨input.adjacency,row,costs⟩ tape).1 = some answer from reached]
        change (AddressedLiveSampleStore.saveWord arena key.1 encoded answer.suffix).1.bind _ = _
        rw [stored,Option.bind_some,descended,Option.bind_some,readStoredRow,loaded,Option.bind_some]
        dsimp only
        rw [decode.1,Option.map_some]
      · simp only [chooseRowsUsing,show (round T ⟨input.adjacency,row,costs⟩ tape).1 = some answer from reached,
          ← choice,frame,pending]
        rfl
      · change final.memory.heap.length ≤ arena.memory.heap.length+(rows.length+1)*span
        rw [Nat.succ_mul]
        omega
      · change final.payloadTotal ≤ arena.payloadTotal+(rows.length+1)*P
        rw [Nat.succ_mul,readWords]
        omega
      · dsimp only [work]
        rw [List.length_cons,Nat.succ_mul]
        change _ ≤ rows.length*liveRowBudget n D B H W+
          (16*(D+1)^2+rowWriteBudget n D B H W+rowReadBudget n D B H+8)
        omega
      · intro query outside
        simp only [List.length_cons] at outside
        have earlier : value query < index+1 ∨ index+1+rows.length ≤ value query := by omega
        have different : value query ≠ value key.1 := by rw [keyValue]; omega
        have distinct : (trim query).1 ≠ (trim key.1).1 := by
          intro equal
          exact different (by simpa only [(trim_spec query).2.1,(trim_spec key.1).2.1] using congrArg value equal)
        rw [untouched query earlier,BinaryPayloadTrie.read_key,BinaryPayloadTrie.read_key]
        change (logical.tree.insert (trim key.1).1 encoded.1).lookup (trim query).1 = _
        rw [BinaryPayloadTrie.Tree.lookup_insert,ite_eq_right distinct]

private def countLiveRows {α : Type*} : List α → ℕ × ℕ
  | [] => (0,1)
  | _::rest =>
    let previous := countLiveRows rest
    let count := BinaryNaturalOperations.add previous.1 1
    (count.1,previous.2+count.2+4)

private theorem countLiveRows_spec {α : Type*} (rows : List α) {C : ℕ} (fits : rows.length ≤ C) :
    (countLiveRows rows).1 = rows.length ∧
      (countLiveRows rows).2 ≤ rows.length*(BinaryRawRational.budget (C+1)+8)+1 := by
  induction rows with
  | nil => simp [countLiveRows]
  | cons row rows ih =>
    simp only [List.length_cons] at fits
    obtain ⟨counted,paid⟩ := ih (by omega)
    have head := BinaryNaturalOperations.add_paid
      ((BinaryNaturalOperations.size_le_self (countLiveRows rows).1).trans (by rw [counted]; omega))
      (show (1 : ℕ).size ≤ C+1 by simp)
    simp only [countLiveRows,BinaryNaturalOperations.add_value,counted,List.length_cons,Nat.succ_mul,true_and]
    rw [counted] at head
    omega

def rowsCountWithWork {n : ℕ} : PhysicalCoverReader.Plan n → ℕ × ℕ
  | .covers rows => countLiveRows rows
  | _ => (0,1)

theorem rowsCountWithWork_spec {n C : ℕ} (plan : PhysicalCoverReader.Plan n)
    (fits : ChargedPhysicalVertexSolver.rowsCount plan ≤ C) :
    (rowsCountWithWork plan).1 = ChargedPhysicalVertexSolver.rowsCount plan ∧
      (rowsCountWithWork plan).2 ≤ ChargedPhysicalVertexSolver.rowsCount plan*(BinaryRawRational.budget (C+1)+8)+1 := by
  cases plan with
  | invalid | infeasible _ | zero _ => exact ⟨rfl,by simp [rowsCountWithWork,ChargedPhysicalVertexSolver.rowsCount]⟩
  | covers rows => exact countLiveRows_spec rows fits

theorem liveRowBudget_mono {n n' D D' B B' H H' W W' : ℕ}
    (dimension : n ≤ n') (extent : D ≤ D') (width : B ≤ B')
    (heap : H ≤ H') (words : W ≤ W') :
    liveRowBudget n D B H W ≤ liveRowBudget n' D' B' H' W' := by
  unfold liveRowBudget rowWriteBudget rowReadBudget rowExecutionBudget
    BinaryRowFrameCodec.budget AddressedRowFrameWords.width BinaryRawRational.budget
  dsimp only
  gcongr

open Polynomial in
theorem liveRowBudget_eval (n D B H W : Polynomial ℕ) (x : ℕ) :
    (liveRowBudget n D B H W).eval x =
      liveRowBudget (n.eval x) (D.eval x) (B.eval x) (H.eval x) (W.eval x) := by
  simp [liveRowBudget,rowWriteBudget,rowReadBudget,rowExecutionBudget,
    BinaryRowFrameCodec.budget,AddressedRowFrameWords.width,BinaryRawRational.budget]

structure ArenaPlanResult (n : ℕ) where
  result : Read ((Output n × ℕ) × Bits) × ℕ
  arena : AddressedLiveSampleStore.Arena
  transport : ℕ

/-- Run a plan using a reserved address interval in the caller's arena. -/
def fromPlanInArena {n : ℕ} (input : BinaryFractionalGuesses.Input n) (costs : FractionalCoverRawCore.RawRow n)
    (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) : Option (ArenaPlanResult n) :=
  match plan with
  | .covers rows => (storeLiveRows input costs round T rows index arena tape).map fun saved =>
      ⟨finishFrameRows saved.choice,saved.arena,saved.work⟩
  | _ => some ⟨fromPlanWithFrameStack input costs round T plan tape,arena,0⟩

private theorem liveRowFrames_fit {n B : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (rows : List (FractionalCoverRawCore.RawRow n)) (tape : Bits)
    (accounted : ∀ y ∈ rows, ∀ bits out,
      (round T ⟨input.adjacency,y,costs⟩ bits).1 = some out → out.paid ≤ (round T ⟨input.adjacency,y,costs⟩ bits).2)
    (width : (fromPlanWithFrameStack input costs round T (.covers rows) tape).1.2.size ≤ B) :
    ∀ frame ∈ (descendRows input costs round T rows tape []).2, frame.1.paid.size ≤ B ∧ frame.2.size ≤ B := by
  let reached := descendRows input costs round T rows tape []
  let reference := chooseRowsWithFrameStack input costs round T rows tape
  have fees := (saved_fee_le reached.1 reached.2).2
  have owned := reached_paid input costs round T rows tape [] (by simp) accounted
  have billed := finishFrameRows_fee reference
  intro frame member
  have paid : frame.2 ≤ reference.1.2 := fees frame member
  exact ⟨(Nat.size_le_size ((owned frame member).trans (paid.trans billed))).trans width,
    (Nat.size_le_size (paid.trans billed)).trans width⟩

theorem fromPlanInArena_spec {n B D H W : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (index : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (accounted : ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
      (round T ⟨input.adjacency,y,costs⟩ bits).1 = some out → out.paid ≤ (round T ⟨input.adjacency,y,costs⟩ bits).2)
    (width : (fromPlanWithFrameStack input costs round T plan tape).1.2.size ≤ B)
    (represented : arena.Represents logical) (extent : logical.next.length ≤ D)
    (range : index+ChargedPhysicalVertexSolver.rowsCount plan ≤ value logical.next)
    (indices : index+ChargedPhysicalVertexSolver.rowsCount plan ≤ D)
    (heapRoom : arena.memory.heap.length+ChargedPhysicalVertexSolver.rowsCount plan*liveRowSpan n D B ≤ H)
    (wordRoom : arena.payloadTotal+ChargedPhysicalVertexSolver.rowsCount plan*AddressedRowFrameWords.width n B ≤ W) :
    let count := ChargedPhysicalVertexSolver.rowsCount plan
    ∃ (out : ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
      fromPlanInArena input costs round T plan index arena tape = some out ∧
      out.result = fromPlanWithFrameStack input costs round T plan tape ∧
      out.arena.Represents returned ∧ returned.next = logical.next ∧
      Extends arena.memory.heap out.arena.memory.heap ∧
      out.arena.memory.heap.length ≤ arena.memory.heap.length+count*liveRowSpan n D B ∧
      out.arena.payloadTotal ≤ arena.payloadTotal+count*AddressedRowFrameWords.width n B ∧
      out.transport ≤ count*liveRowBudget n D B H W ∧
      ∀ query, value query < index ∨ index+count ≤ value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    exact ⟨_,logical,rfl,rfl,represented,rfl,Extends.refl _,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.zero_le _,fun _ _ => rfl⟩
  | covers rows =>
    let reference := chooseRowsWithFrameStack input costs round T rows tape
    have fits := liveRowFrames_fit input costs round T rows tape (accounted rows rfl) width
    obtain ⟨saved,returned,found,choice,tracks,retained,extension,cells,words,paid,untouched⟩ :=
      storeLiveRowsUsing_spec input resumeFrame costs round T rows index arena logical tape
        fits represented range indices extent heapRoom wordRoom
    have observed : saved.choice = reference :=
      choice.trans ((chooseRowsUsing_reference input costs round T rows tape).trans
        (chooseRowsWithFrameStack_reference input costs round T rows tape).symm)
    refine ⟨⟨finishFrameRows saved.choice,saved.arena,saved.work⟩,returned,?_,?_,tracks,retained,
      extension,cells,words,paid,untouched⟩
    · simp only [fromPlanInArena,storeLiveRows,found,Option.map_some]
    · change finishFrameRows saved.choice = finishFrameRows reference
      rw [observed]

private def rowChoiceView {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (chosen : Read (RowResult D)×ℕ) : Option (Option (Flags n)×Bits) :=
  chosen.1.1.map fun tail => (tail.1.1.map ChargedCutSelection.Scored.value,tail.2)

private def addRowChoice {n : ℕ} (D : BinaryFractionalGuesses.Input n) (mask : Flags n)
    (prior : Option (Flags n)×Bits) : Option (Flags n)×Bits :=
  (some (prior.1.elim mask (EncodedCutSelection.cheaper (decodeRow D.costs) mask)),prior.2)

private theorem resumeFrame_view {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (later : Read (RowResult D)×ℕ) (frame : AddressedRowFrameWords.Frame n) :
    rowChoiceView (resumeFrame later frame) = (rowChoiceView later).map (addRowChoice D frame.mask) := by
  cases seen : later.1.1 with
  | none => simp only [resumeFrame,resumeRow,rowChoiceView,seen,Read.failure,Option.map_none]
  | some tail =>
    simp only [resumeFrame,resumeRow,selectResultWithControl,rowChoiceView,seen,Option.map_some,
      ChargedCutSelection.selectWithControl_value,ChargedCutSelection.select_value,addRowChoice]

private def RowPricesFit {n : ℕ} {D : BinaryFractionalGuesses.Input n} (width : ℕ)
    (chosen : Read (RowResult D)×ℕ) : Prop :=
  ∀ scored, (chosen.1.1.bind fun tail => tail.1.1) = some scored → StoredBounded scored.price width

/-- Use the machine row selector during readback. The logical round fees
are retained, and the framed price work is recorded with the closing work. -/
private def resumeMachineFrame {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width) : CloseRow D :=
  fun later frame =>
    let chosen : Read (RowResult D)×ℕ := match later.1.1 with
      | none => (Read.failure,0)
      | some tail =>
        let picked := MachineCoverRowChoice.choose D.costs frame.mask tail.1.1 positive fields
        let paid := BinaryNaturalOperations.add frame.paid tail.1.2
        ((some ((some picked.1,paid.1),tail.2),0),picked.2+paid.2+4)
    let fee := CachedScalarRead.sumMeasured [frame.fee,later.1.2,chosen.1.2,4]
    ((chosen.1.1,fee.1),later.2+chosen.2+fee.2+8)

private theorem resumeMachineFrame_refines {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (later : Read (RowResult D)×ℕ) (frame : AddressedRowFrameWords.Frame n)
    (fit : RowPricesFit (MachineCoverRowChoice.priceWidth n width) later) :
    let next := resumeMachineFrame D positive fields later frame
    rowChoiceView next = (rowChoiceView later).map (addRowChoice D frame.mask) ∧
      RowPricesFit (MachineCoverRowChoice.priceWidth n width) next := by
  cases found : later.1.1 with
  | none =>
    constructor
    · simp only [resumeMachineFrame,rowChoiceView,found,Read.failure,Option.map_none]
    · intro result reached
      simp only [resumeMachineFrame,found,Read.failure,Option.bind_none,reduceCtorEq] at reached
  | some tail =>
    have previous : ∀ stored, tail.1.1 = some stored →
        StoredBounded stored.price (MachineCoverRowChoice.priceWidth n width) := by
      intro stored reached
      apply fit stored
      simpa only [found,Option.bind_some] using reached
    let pick := MachineCoverRowChoice.choose D.costs frame.mask tail.1.1 positive fields
    obtain ⟨value,stored,_⟩ := MachineCoverRowChoice.choose_spec D.costs frame.mask tail.1.1 positive fields previous
    simp only [resumeMachineFrame,rowChoiceView,found,Option.map_some,addRowChoice,RowPricesFit,Option.bind_some]
    refine ⟨congrArg (fun mask => some (mask,tail.2)) ?_,?_⟩
    · rw [show some pick.1.value = _ from value,ChargedCutSelection.select_value]
    · intro result equal
      rw [← Option.some.inj equal]
      exact stored

private def storedRowsView {n : ℕ} {D : BinaryFractionalGuesses.Input n} (saved : StoredLiveRows D) :
    Option (Option (Flags n)×Bits)×AddressedLiveSampleStore.Arena×ℕ :=
  (rowChoiceView saved.choice,saved.arena,saved.work)

private def StoredRowsRefine {n : ℕ} {D : BinaryFractionalGuesses.Input n} (width : ℕ)
    (next old : Option (StoredLiveRows D)) : Prop :=
  next.map storedRowsView = old.map storedRowsView ∧
    ∀ saved, next = some saved → RowPricesFit width saved.choice

private theorem storedRows_none {n width : ℕ} {D : BinaryFractionalGuesses.Input n} :
    StoredRowsRefine (D:=D) width none none :=
  ⟨rfl,by intro _ impossible; cases impossible⟩

private theorem readStoredRow_agrees {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (key tape : Bits) (paid : ℕ) (next old : StoredLiveRows D)
    (same : storedRowsView next = storedRowsView old)
    (fit : RowPricesFit (MachineCoverRowChoice.priceWidth n width) next.choice) :
    StoredRowsRefine (MachineCoverRowChoice.priceWidth n width)
      (readStoredRow (resumeMachineFrame D positive fields) key tape paid next)
      (readStoredRow resumeFrame key tape paid old) := by
  have arena : next.arena = old.arena := congrArg (fun view => view.2.1) same
  have work : next.work = old.work := congrArg (fun view => view.2.2) same
  have choice : rowChoiceView next.choice = rowChoiceView old.choice := congrArg Prod.fst same
  simp only [readStoredRow,arena]
  cases found : (AddressedLiveSampleLoad.loadWord old.arena key tape).1 with
  | none =>
    simp only [Option.bind_none]
    exact storedRows_none
  | some pair =>
    obtain ⟨bytes,returned⟩ := pair
    simp only [Option.bind_some]
    cases decoded : (BinaryRowFrameCodec.read n bytes).1 with
    | none =>
      simp only [Option.map_none]
      exact storedRows_none
    | some frame =>
      obtain ⟨observed,priced⟩ := resumeMachineFrame_refines D positive fields next.choice frame fit
      have sameChoice : rowChoiceView (resumeMachineFrame D positive fields next.choice frame) =
          rowChoiceView (resumeFrame old.choice frame) := by
        rw [observed,choice,resumeFrame_view]
      simp only [Option.map_some,StoredRowsRefine,storedRowsView,sameChoice,work]
      refine ⟨trivial,?_⟩
      intro saved eq
      cases Option.some.inj eq
      exact priced

private theorem readAfterStoredRows_agrees {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (key tape : Bits) (paid : ℕ) (next old : Option (StoredLiveRows D))
    (same : StoredRowsRefine (MachineCoverRowChoice.priceWidth n width) next old) :
    StoredRowsRefine (MachineCoverRowChoice.priceWidth n width)
      (next.bind (readStoredRow (resumeMachineFrame D positive fields) key tape paid))
      (old.bind (readStoredRow resumeFrame key tape paid)) := by
  rcases same with ⟨view,price⟩
  cases next <;> cases old
  · exact storedRows_none
  · simp only [Option.map_none,Option.map_some,reduceCtorEq] at view
  · simp only [Option.map_none,Option.map_some,reduceCtorEq] at view
  · exact readStoredRow_agrees D positive fields key tape paid _ _ (Option.some.inj view) (price _ rfl)

private theorem storeLiveRowsMachine_agrees {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (rows : List (FractionalCoverRawCore.RawRow n)) (index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) :
    StoredRowsRefine (MachineCoverRowChoice.priceWidth n width)
      (storeLiveRowsUsing D (resumeMachineFrame D positive fields) costs round T rows index arena tape)
      (storeLiveRows D costs round T rows index arena tape) := by
  induction rows generalizing index arena tape with
  | nil =>
    refine ⟨rfl,?_⟩
    intro saved seen
    cases Option.some.inj seen
    intro winner detected
    simp only [Option.bind_some,reduceCtorEq] at detected
  | cons row rows ih =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    cases reached : first.1 with
    | none =>
      simp only [storeLiveRows,storeLiveRowsUsing,show (round T ⟨D.adjacency,row,costs⟩ tape).1 = none from reached]
      refine ⟨rfl,?_⟩
      intro saved seen
      cases Option.some.inj seen
      intro winner detected
      simp only [Option.bind_none,reduceCtorEq] at detected
    | some answer =>
      let key := DirectNaturalView.encode index
      let payload := BinaryRowFrameCodec.write (frameWord (answer,first.2))
      let saved := AddressedLiveSampleStore.saveWord arena key.1 payload answer.suffix
      simp only [storeLiveRows,storeLiveRowsUsing,show (round T ⟨D.adjacency,row,costs⟩ tape).1 = some answer from reached]
      change StoredRowsRefine _ (saved.1.bind _) (saved.1.bind _)
      cases written : saved.1 with
      | none => exact storedRows_none
      | some next =>
        exact readAfterStoredRows_agrees D positive fields key.1 answer.suffix (key.2+saved.2) _ _
          (ih (index+1) next answer.suffix)

def planView {n : ℕ} (result : Read ((Output n×ℕ)×Bits)×ℕ) : Option (Output n×Bits) :=
  result.1.1.map fun (chosen,suffix) => (chosen.1,suffix)

private theorem finishFrameRows_view {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D)×ℕ) :
    planView (finishFrameRows choice) = (rowChoiceView choice).map fun (mask,suffix) =>
      (mask.elim .invalid .cut,suffix) := by
  cases found : choice.1.1 <;>
    simp only [planView,finishFrameRows,rowChoiceView,found,Option.map_none,Option.map_some,ChargedCutSelection.result]

/-- Read covered rows through the shared arena and close the reached prefix
with the fixed rational price and comparison programs. -/
def fromPlanWithMachineRowsInArena {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (index : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width) : Option (ArenaPlanResult n) :=
  match plan with
  | .covers rows => (storeLiveRowsUsing D (resumeMachineFrame D positive fields) costs round T rows index arena tape).map
      fun saved => ⟨finishFrameRows saved.choice,saved.arena,saved.work⟩
  | _ => some ⟨fromPlanWithFrameStack D costs round T plan tape,arena,0⟩

private def arenaPlanView {n : ℕ} (value : ArenaPlanResult n) :
    Option (Output n×Bits)×AddressedLiveSampleStore.Arena×ℕ :=
  (planView value.result,value.arena,value.transport)

theorem fromPlanWithMachineRowsInArena_observe {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (index : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width) :
    (fromPlanWithMachineRowsInArena D costs round T plan index arena tape positive fields).map arenaPlanView =
      (fromPlanInArena D costs round T plan index arena tape).map arenaPlanView := by
  cases plan with
  | invalid | infeasible _ | zero _ => rfl
  | covers rows =>
    have agrees := (storeLiveRowsMachine_agrees D costs round T positive fields rows index arena tape).1
    have key := congrArg (Option.map fun view =>
      (view.1.map fun (mask,suffix) => (mask.elim Output.invalid Output.cut,suffix),view.2.1,view.2.2)) agrees
    simpa only [fromPlanInArena,fromPlanWithMachineRowsInArena,Option.map_map,Function.comp_def,
      arenaPlanView,storedRowsView,finishFrameRows_view] using key

private def selectedRowFee {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D)×ℕ) : ℕ :=
  (choice.1.1.map fun result => result.1.2).getD 0

private def closingRowBudget {R : Type*} [Semiring R] (n width cap : R) : R :=
  MachineCoverRowChoice.budget n width+(BinaryRawRational.budget cap+4)+4*(96*(cap+2)^2+4)+13

private theorem sumFourRowFees_paid {a b c d cap : ℕ} (capFit : a+b+c+d ≤ cap) :
    (CachedScalarRead.sumMeasured [a,b,c,d]).2 ≤ 4*(96*(cap+2)^2+4)+1 := by
  let fees := [a,b,c,d]
  have total : fees.sum ≤ cap := by
    simp only [fees,List.sum_cons,List.sum_nil,Nat.add_zero]
    simpa only [Nat.add_assoc] using capFit
  have fits := (BinaryNaturalOperations.size_le_self fees.sum).trans total
  simpa only [fees,List.length_cons,List.length_nil] using CachedScalarRead.sum_paid fees fits

private theorem resumeFrame_previous_fees_le {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D)×ℕ) (frame : AddressedRowFrameWords.Frame n) :
    choice.1.2+selectedRowFee choice ≤
      (resumeFrame choice frame).1.2+selectedRowFee (resumeFrame choice frame) := by
  cases found : choice.1.1 with
  | none =>
    simp only [resumeFrame,resumeRow,selectedRowFee,found,Read.failure,Option.map_none,Option.getD_none,
      CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  | some result =>
    simp only [resumeFrame,resumeRow,selectedRowFee,found,selectResultWithControl,Option.map_some,Option.getD_some,
      CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

private theorem resumeFrame_previous_work_le {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (choice : Read (RowResult D)×ℕ) (frame : AddressedRowFrameWords.Frame n) :
    choice.2 ≤ (resumeFrame choice frame).2 := by
  cases found : choice.1.1 <;> simp only [resumeFrame,resumeRow,found] <;> omega

private theorem resumeMachineFrame_paid {n width : ℕ} {D : BinaryFractionalGuesses.Input n}
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (next old : Read (RowResult D)×ℕ) (frame : AddressedRowFrameWords.Frame n)
    (matched : rowChoiceView next = rowChoiceView old)
    (roundFee : next.1.2 ≤ old.1.2) (selectedFee : selectedRowFee next ≤ selectedRowFee old)
    (fit : RowPricesFit (MachineCoverRowChoice.priceWidth n width) next) :
    let after := resumeMachineFrame D positive fields next frame
    let before := resumeFrame old frame
    after.1.2 ≤ before.1.2 ∧ selectedRowFee after ≤ selectedRowFee before ∧
      after.2 ≤ next.2+closingRowBudget n width (before.1.2+selectedRowFee before) := by
  let after := resumeMachineFrame D positive fields next frame
  let before := resumeFrame old frame
  let cap := before.1.2+selectedRowFee before
  change after.1.2 ≤ before.1.2 ∧ selectedRowFee after ≤ selectedRowFee before ∧
    after.2 ≤ next.2+closingRowBudget n width cap
  have afterFees : after.1.2 = frame.fee+next.1.2+4 := by
    cases found : next.1.1 <;>
      simp only [after,resumeMachineFrame,found,Read.failure,CachedScalarRead.sum_value,
        List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
  have oldFees : frame.fee+old.1.2+4 ≤ before.1.2 := by
    cases found : old.1.1 with
    | none =>
      simp only [before,resumeFrame,resumeRow,found,Read.failure,CachedScalarRead.sum_value,
        List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,Nat.add_assoc,le_refl]
    | some tail =>
      simp only [before,resumeFrame,resumeRow,found,selectResultWithControl,CachedScalarRead.sum_value,
        List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  have afterFee : after.1.2 ≤ before.1.2 := by omega
  have addFits : frame.fee+next.1.2+0+4 ≤ cap := by dsimp only [cap]; omega
  have addition := sumFourRowFees_paid addFits
  refine ⟨afterFee,?_⟩
  cases reached : next.1.1 with
  | none =>
    cases previous : old.1.1 with
    | none =>
      have out : selectedRowFee after = 0 := by
        simp only [after,resumeMachineFrame,reached,Read.failure,selectedRowFee,Option.map_none,Option.getD_none]
      have work : after.2 = next.2+(CachedScalarRead.sumMeasured [frame.fee,next.1.2,0,4]).2+8 := by
        simp only [after,resumeMachineFrame,reached,Read.failure,Nat.add_zero]
      rw [out,work]
      unfold closingRowBudget
      omega
    | some prior =>
      simp only [rowChoiceView,reached,previous,Option.map_none,Option.map_some,reduceCtorEq] at matched
  | some current =>
    cases previous : old.1.1 with
    | none =>
      simp only [rowChoiceView,reached,previous,Option.map_none,Option.map_some,reduceCtorEq] at matched
    | some prior =>
      let picked := MachineCoverRowChoice.choose D.costs frame.mask current.1.1 positive fields
      let paid := BinaryNaturalOperations.add frame.paid current.1.2
      let hostFee := (ChargedCutSelection.selectWithControl (frame.mask,0) (prior.1.1,0)).1.2
      have smaller : current.1.2 ≤ prior.1.2 := by
        simpa only [selectedRowFee,reached,previous,Option.map_some,Option.getD_some] using selectedFee
      have afterSelected : selectedRowFee after = frame.paid+current.1.2 := by
        simp only [selectedRowFee,after,resumeMachineFrame,reached,Option.map_some,Option.getD_some,
          BinaryNaturalOperations.add_value]
      have beforeSelected : selectedRowFee before = frame.paid+prior.1.2+hostFee := by
        simp only [selectedRowFee,before,resumeFrame,resumeRow,previous,selectResultWithControl,
          Option.map_some,Option.getD_some,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,
          Nat.add_zero,Nat.add_assoc,hostFee]
      have bill : selectedRowFee after ≤ selectedRowFee before := by
        rw [afterSelected,beforeSelected]
        omega
      have headFit : frame.paid.size ≤ cap := (BinaryNaturalOperations.size_le_self _).trans (by
        dsimp only [cap]; rw [beforeSelected]; omega)
      have tailFit : current.1.2.size ≤ cap := (BinaryNaturalOperations.size_le_self _).trans (by
        dsimp only [cap]; rw [beforeSelected]; omega)
      have paidAdd : paid.2 ≤ BinaryRawRational.budget cap+4 := BinaryNaturalOperations.add_paid headFit tailFit
      have priorPrice : ∀ price, current.1.1 = some price →
          StoredBounded price.price (MachineCoverRowChoice.priceWidth n width) := by
        intro price present
        apply fit price
        simpa only [reached,Option.bind_some] using present
      have paidPick : picked.2 ≤ MachineCoverRowChoice.budget n width :=
        (MachineCoverRowChoice.choose_spec D.costs frame.mask current.1.1 positive fields priorPrice).2.2
      have work : after.2 = next.2+(picked.2+paid.2+4)+
          (CachedScalarRead.sumMeasured [frame.fee,next.1.2,0,4]).2+8 := by
        simp only [after,resumeMachineFrame,reached,paid,picked]
      refine ⟨bill,?_⟩
      rw [work]
      unfold closingRowBudget
      omega

private theorem closingRowBudget_mono {n width small large : ℕ} (le : small ≤ large) :
    closingRowBudget n width small ≤ closingRowBudget n width large := by
  unfold closingRowBudget BinaryRawRational.budget
  gcongr

private structure RowMeterLE {n : ℕ} {D : BinaryFractionalGuesses.Input n}
    (width count : ℕ) (next old : StoredLiveRows D) : Prop where
  roundFee : next.choice.1.2 ≤ old.choice.1.2
  winnerFee : selectedRowFee next.choice ≤ selectedRowFee old.choice
  work : next.choice.2 ≤ old.choice.2+count*closingRowBudget n width (old.choice.1.2+selectedRowFee old.choice)

private theorem readStoredRow_paid {n width count : ℕ} (D : BinaryFractionalGuesses.Input n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (key bits : Bits) (spent : ℕ) (next old after before : StoredLiveRows D)
    (same : storedRowsView next = storedRowsView old)
    (fit : RowPricesFit (MachineCoverRowChoice.priceWidth n width) next.choice)
    (prior : RowMeterLE width count next old)
    (wroteAfter : readStoredRow (resumeMachineFrame D positive fields) key bits spent next = some after)
    (wroteBefore : readStoredRow resumeFrame key bits spent old = some before) :
    RowMeterLE width (count+1) after before := by
  have arena : next.arena = old.arena := congrArg (fun view => view.2.1) same
  have choice : rowChoiceView next.choice = rowChoiceView old.choice := congrArg Prod.fst same
  simp only [readStoredRow,arena] at wroteAfter
  simp only [readStoredRow] at wroteBefore
  cases found : (AddressedLiveSampleLoad.loadWord old.arena key bits).1 with
  | none =>
    simp only [found,Option.bind_none,reduceCtorEq] at wroteAfter
  | some stored =>
    obtain ⟨bytes,returned⟩ := stored
    simp only [found,Option.bind_some] at wroteAfter wroteBefore
    cases decoded : (BinaryRowFrameCodec.read n bytes).1 with
    | none =>
      simp only [decoded,Option.map_none,reduceCtorEq] at wroteAfter
    | some frame =>
      simp only [decoded,Option.map_some,Option.some.injEq] at wroteAfter wroteBefore
      subst after
      subst before
      obtain ⟨fee,selected,measured⟩ := resumeMachineFrame_paid positive fields
        next.choice old.choice frame choice prior.roundFee prior.winnerFee fit
      have amount := closingRowBudget_mono (n:=n) (width:=width)
        (resumeFrame_previous_fees_le old.choice frame)
      have measuredBefore := resumeFrame_previous_work_le old.choice frame
      have continued := prior.work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left count amount) _)
      refine ⟨fee,selected,?_⟩
      change (resumeMachineFrame D positive fields next.choice frame).2 ≤
        (resumeFrame old.choice frame).2+(count+1)*closingRowBudget n width
          ((resumeFrame old.choice frame).1.2+selectedRowFee (resumeFrame old.choice frame))
      rw [Nat.add_mul,Nat.one_mul]
      omega

private theorem storeLiveRowsMachine_paid {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (rows : List (FractionalCoverRawCore.RawRow n)) (index : ℕ)
    (arena : AddressedLiveSampleStore.Arena) (tape : Bits) (after before : StoredLiveRows D)
    (wroteAfter : storeLiveRowsUsing D (resumeMachineFrame D positive fields) costs round T rows index arena tape = some after)
    (wroteBefore : storeLiveRows D costs round T rows index arena tape = some before) :
    RowMeterLE width rows.length after before := by
  induction rows generalizing index arena tape after before with
  | nil =>
    have eq : after = before := Option.some.inj (wroteAfter.symm.trans wroteBefore)
    subst after
    exact ⟨le_rfl,le_rfl,Nat.le_add_right _ _⟩
  | cons row rows ih =>
    let first := round T ⟨D.adjacency,row,costs⟩ tape
    cases reached : first.1 with
    | none =>
      simp only [storeLiveRows,storeLiveRowsUsing,
        show (round T ⟨D.adjacency,row,costs⟩ tape).1 = none from reached] at wroteAfter wroteBefore
      have eq : after = before := Option.some.inj (wroteAfter.symm.trans wroteBefore)
      subst after
      exact ⟨le_rfl,le_rfl,Nat.le_add_right _ _⟩
    | some answer =>
      let key := DirectNaturalView.encode index
      let payload := BinaryRowFrameCodec.write (frameWord (answer,first.2))
      let saved := AddressedLiveSampleStore.saveWord arena key.1 payload answer.suffix
      simp only [storeLiveRows,storeLiveRowsUsing,
        show (round T ⟨D.adjacency,row,costs⟩ tape).1 = some answer from reached] at wroteAfter wroteBefore
      change saved.1.bind _ = some after at wroteAfter
      change saved.1.bind _ = some before at wroteBefore
      cases written : saved.1 with
      | none => simp only [written,Option.bind_none,reduceCtorEq] at wroteAfter
      | some prepared =>
        rw [written,Option.bind_some] at wroteAfter wroteBefore
        let next := storeLiveRowsUsing D (resumeMachineFrame D positive fields) costs round T rows
          (index+1) prepared answer.suffix
        let old := storeLiveRows D costs round T rows (index+1) prepared answer.suffix
        change next.bind _ = some after at wroteAfter
        change old.bind _ = some before at wroteBefore
        cases nextFound : next with
        | none => simp only [nextFound,Option.bind_none,reduceCtorEq] at wroteAfter
        | some newRows =>
          cases oldFound : old with
          | none => simp only [oldFound,Option.bind_none,reduceCtorEq] at wroteBefore
          | some oldRows =>
            simp only [nextFound,oldFound,Option.bind_some] at wroteAfter wroteBefore
            obtain ⟨view,fits⟩ := storeLiveRowsMachine_agrees D costs round T positive fields rows
              (index+1) prepared answer.suffix
            change next.map storedRowsView = old.map storedRowsView at view
            simp only [nextFound,oldFound,Option.map_some,Option.some.injEq] at view
            have prior := ih (index+1) prepared answer.suffix newRows oldRows nextFound oldFound
            exact readStoredRow_paid D positive fields key.1 answer.suffix (key.2+saved.2) newRows oldRows after before
              view (fits newRows nextFound) prior wroteAfter wroteBefore

def planSelectionFee {n : ℕ}
    (result : Read ((Output n×ℕ)×Bits)×ℕ) : ℕ :=
  (result.1.1.map fun chosen => chosen.1.2).getD 0

/-- Bound the additional recorded work when readback uses the machine row selector. -/
def machineRowPlanBudget {R : Type*} [Semiring R] (n width count previous : R) : R :=
  count*closingRowBudget n width previous+3*(96*(previous+2)^2+4)+BinaryRawRational.budget previous+13

open Polynomial in
theorem machineRowPlanBudget_eval (n width count previous : Polynomial ℕ) (x : ℕ) :
    (machineRowPlanBudget n width count previous).eval x =
      machineRowPlanBudget (n.eval x) (width.eval x) (count.eval x) (previous.eval x) := by
  simp only [machineRowPlanBudget,closingRowBudget,MachineCoverRowChoice.budget_eval,BinaryRawRational.budget,
    eval_mul,eval_add,eval_pow,eval_ofNat]

theorem machineRowPlanBudget_mono {n N width W count C small large : ℕ}
    (dimension : n ≤ N) (fields : width ≤ W) (rows : count ≤ C) (prior : small ≤ large) :
    machineRowPlanBudget n width count small ≤ machineRowPlanBudget N W C large := by
  have comparison := MachineCoverRowChoice.budget_mono dimension fields
  have closing : closingRowBudget n width small ≤ closingRowBudget N W large := by
    unfold closingRowBudget BinaryRawRational.budget
    gcongr
  unfold machineRowPlanBudget BinaryRawRational.budget
  gcongr

private theorem finishFrameRows_paid {n width count : ℕ} {D : BinaryFractionalGuesses.Input n}
    (next old : StoredLiveRows D) (same : rowChoiceView next.choice = rowChoiceView old.choice)
    (prior : RowMeterLE width count next old) :
    let after := finishFrameRows next.choice
    let before := finishFrameRows old.choice
    after.1.2 ≤ before.1.2 ∧ planSelectionFee after ≤ planSelectionFee before ∧
      after.2 ≤ before.2+machineRowPlanBudget n width count (before.1.2+planSelectionFee before) := by
  let after := finishFrameRows next.choice
  let before := finishFrameRows old.choice
  let cap := before.1.2+planSelectionFee before
  let amounts := [next.choice.1.2,4*n,10]
  let billed := CachedScalarRead.sumMeasured amounts
  have afterFee : after.1.2 = next.choice.1.2+4*n+10 := by
    cases reached : next.choice.1.1 <;>
      simp only [after,finishFrameRows,reached,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
  have beforeFee : before.1.2 = old.choice.1.2+4*n+10 := by
    cases reached : old.choice.1.1 <;>
      simp only [before,finishFrameRows,reached,CachedScalarRead.sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
  have amountFits : amounts.sum ≤ cap := by
    simp only [cap,amounts,beforeFee,List.sum_cons,List.sum_nil,Nat.add_zero]
    have fee := prior.roundFee
    omega
  have billedWork : billed.2 ≤ 3*(96*(cap+2)^2+4)+1 := by
    have widths := (BinaryNaturalOperations.size_le_self amounts.sum).trans amountFits
    simpa only [billed,amounts,List.length_cons,List.length_nil] using CachedScalarRead.sum_paid amounts widths
  have recorded : old.choice.2 ≤ before.2 := by
    cases reached : old.choice.1.1 <;> simp only [before,finishFrameRows,reached] <;> omega
  change after.1.2 ≤ before.1.2 ∧ planSelectionFee after ≤ planSelectionFee before ∧
    after.2 ≤ before.2+machineRowPlanBudget n width count cap
  have covered : after.1.2 ≤ before.1.2 := by
    rw [afterFee,beforeFee]
    exact Nat.add_le_add_right (Nat.add_le_add_right prior.roundFee _) _
  refine ⟨covered,?_⟩
  cases reached : next.choice.1.1 with
  | none =>
    cases seen : old.choice.1.1 with
    | none =>
      have extra : closingRowBudget n width (old.choice.1.2+selectedRowFee old.choice) ≤ closingRowBudget n width cap := by
        apply closingRowBudget_mono
        simp only [cap,selectedRowFee,seen,Option.map_none,Option.getD_none,Nat.add_zero]
        rw [beforeFee]
        omega
      have measured := prior.work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left count extra) _)
      have selected : planSelectionFee after = 0 := by
        simp only [after,finishFrameRows,reached,planSelectionFee,Option.map_none,Option.getD_none]
      have total : after.2 = next.choice.2+billed.2+4 := by simp only [after,finishFrameRows,reached,billed,amounts]
      rw [selected,total]
      unfold machineRowPlanBudget
      omega
    | some earlier =>
      simp only [rowChoiceView,reached,seen,Option.map_none,Option.map_some,reduceCtorEq] at same
  | some newest =>
    cases seen : old.choice.1.1 with
    | none =>
      simp only [rowChoiceView,reached,seen,Option.map_none,Option.map_some,reduceCtorEq] at same
    | some earlier =>
      let overhead := 4*n+10
      let amount := BinaryNaturalOperations.add newest.1.2 overhead
      have nextFee : planSelectionFee after = newest.1.2+overhead := by
        simp only [after,finishFrameRows,reached,planSelectionFee,Option.map_some,Option.getD_some,
          BinaryNaturalOperations.add_value,overhead]
      have oldFee : planSelectionFee before = earlier.1.2+overhead := by
        simp only [before,finishFrameRows,seen,planSelectionFee,Option.map_some,Option.getD_some,
          BinaryNaturalOperations.add_value,overhead]
      have selection : newest.1.2 ≤ earlier.1.2 := by
        simpa only [selectedRowFee,reached,seen,Option.map_some,Option.getD_some] using prior.winnerFee
      have extra : closingRowBudget n width (old.choice.1.2+selectedRowFee old.choice) ≤ closingRowBudget n width cap := by
        apply closingRowBudget_mono
        simp only [cap,selectedRowFee,seen,Option.map_some,Option.getD_some,oldFee,beforeFee,overhead]
        omega
      have measured := prior.work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left count extra) _)
      have previousFits : newest.1.2.size ≤ cap :=
        (BinaryNaturalOperations.size_le_self _).trans (by dsimp only [cap]; rw [oldFee]; omega)
      have overheadFits : overhead.size ≤ cap :=
        (BinaryNaturalOperations.size_le_self _).trans (by dsimp only [cap]; rw [oldFee]; omega)
      have selectedWork : amount.2 ≤ BinaryRawRational.budget cap+4 :=
        BinaryNaturalOperations.add_paid previousFits overheadFits
      have total : after.2 = next.choice.2+billed.2+amount.2+8 := by
        simp only [after,finishFrameRows,reached,billed,amounts,amount,overhead]
      rw [nextFee,oldFee,total]
      unfold machineRowPlanBudget
      exact ⟨Nat.add_le_add_right selection _,by omega⟩

theorem fromPlanWithMachineRowsInArena_paid {n width : ℕ} (D : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (index : ℕ) (arena : AddressedLiveSampleStore.Arena) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get D.costs i) width)
    (after before : ArenaPlanResult n)
    (arrived : fromPlanWithMachineRowsInArena D costs round T plan index arena tape positive fields = some after)
    (past : fromPlanInArena D costs round T plan index arena tape = some before) :
    after.result.1.2 ≤ before.result.1.2 ∧ planSelectionFee after.result ≤ planSelectionFee before.result ∧
      after.result.2 ≤ before.result.2+machineRowPlanBudget n width (ChargedPhysicalVertexSolver.rowsCount plan)
        (before.result.1.2+planSelectionFee before.result) := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    have equal : after = before := Option.some.inj (arrived.symm.trans past)
    subst after
    exact ⟨le_rfl,le_rfl,Nat.le_add_right _ _⟩
  | covers rows =>
    let next := storeLiveRowsUsing D (resumeMachineFrame D positive fields) costs round T rows index arena tape
    let old := storeLiveRows D costs round T rows index arena tape
    change next.map _ = some after at arrived
    change old.map _ = some before at past
    cases collected : next with
    | none => simp only [collected,Option.map_none,reduceCtorEq] at arrived
    | some newRows =>
      cases previous : old with
      | none => simp only [previous,Option.map_none,reduceCtorEq] at past
      | some oldRows =>
        simp only [collected,previous,Option.map_some,Option.some.injEq] at arrived past
        subst after
        subst before
        have agreement := (storeLiveRowsMachine_agrees D costs round T positive fields rows index arena tape).1
        change next.map storedRowsView = old.map storedRowsView at agreement
        simp only [collected,previous,Option.map_some,Option.some.injEq] at agreement
        have same : rowChoiceView newRows.choice = rowChoiceView oldRows.choice := congrArg Prod.fst agreement
        have paid := storeLiveRowsMachine_paid D costs round T positive fields rows index arena tape newRows oldRows
          collected previous
        exact finishFrameRows_paid newRows oldRows same paid

/-- The same row recursion before it is installed in an addressed arena. -/
def fromPlanWithMachineRows {n width : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get input.costs i) width) : Read ((Output n×ℕ)×Bits)×ℕ :=
  match plan with
  | .covers rows => finishFrameRows (chooseRowsUsing input (resumeMachineFrame input positive fields) costs round T rows tape)
  | _ => fromPlanWithFrameStack input costs round T plan tape

theorem fromPlanWithMachineRowsInArena_spec {n B D H W width : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (index : ℕ) (arena : AddressedLiveSampleStore.Arena) (logical : BinaryPayloadTrie.Store) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get input.costs i) width)
    (accounted : ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
      (round T ⟨input.adjacency,y,costs⟩ bits).1 = some out → out.paid ≤ (round T ⟨input.adjacency,y,costs⟩ bits).2)
    (frameWidth : (fromPlanWithFrameStack input costs round T plan tape).1.2.size ≤ B)
    (represented : arena.Represents logical) (extent : logical.next.length ≤ D)
    (range : index+ChargedPhysicalVertexSolver.rowsCount plan ≤ value logical.next)
    (indices : index+ChargedPhysicalVertexSolver.rowsCount plan ≤ D)
    (heapRoom : arena.memory.heap.length+ChargedPhysicalVertexSolver.rowsCount plan*liveRowSpan n D B ≤ H)
    (wordRoom : arena.payloadTotal+ChargedPhysicalVertexSolver.rowsCount plan*AddressedRowFrameWords.width n B ≤ W) :
    let count := ChargedPhysicalVertexSolver.rowsCount plan
    ∃ (out : ArenaPlanResult n) (returned : BinaryPayloadTrie.Store),
      fromPlanWithMachineRowsInArena input costs round T plan index arena tape positive fields = some out ∧
      out.result = fromPlanWithMachineRows input costs round T plan tape positive fields ∧
      out.arena.Represents returned ∧ returned.next = logical.next ∧
      Extends arena.memory.heap out.arena.memory.heap ∧
      out.arena.memory.heap.length ≤ arena.memory.heap.length+count*liveRowSpan n D B ∧
      out.arena.payloadTotal ≤ arena.payloadTotal+count*AddressedRowFrameWords.width n B ∧
      out.transport ≤ count*liveRowBudget n D B H W ∧
      ∀ query, value query < index ∨ index+count ≤ value query →
        (BinaryPayloadTrie.read returned query).1 = (BinaryPayloadTrie.read logical query).1 := by
  cases plan with
  | invalid | infeasible _ | zero _ =>
    exact ⟨_,logical,rfl,rfl,represented,rfl,Extends.refl _,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.zero_le _,fun _ _ => rfl⟩
  | covers rows =>
    have fits := liveRowFrames_fit input costs round T rows tape (accounted rows rfl) frameWidth
    obtain ⟨saved,returned,found,choice,tracks,retained,extension,cells,words,paid,untouched⟩ :=
      storeLiveRowsUsing_spec input (resumeMachineFrame input positive fields) costs round T rows index arena logical tape
        fits represented range indices extent heapRoom wordRoom
    refine ⟨⟨finishFrameRows saved.choice,saved.arena,saved.work⟩,returned,?_,?_,tracks,retained,
      extension,cells,words,paid,untouched⟩
    · simp only [fromPlanWithMachineRowsInArena,found,Option.map_some]
    · simp only [fromPlanWithMachineRows,choice]

/-- The row recursion keeps the exact cut or failure and literal unread tape.
The two old fees dominate the binary closure widths used by the new run. -/
theorem fromPlanWithMachineRows_refines {n width : ℕ} (input : BinaryFractionalGuesses.Input n)
    (costs : FractionalCoverRawCore.RawRow n) (round : Runner n) (T : ℕ) (plan : PhysicalCoverReader.Plan n)
    (tape : Bits) (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get input.costs i) width)
    (accounted : ∀ rows, plan = .covers rows → ∀ y ∈ rows, ∀ bits out,
      (round T ⟨input.adjacency,y,costs⟩ bits).1 = some out → out.paid ≤ (round T ⟨input.adjacency,y,costs⟩ bits).2) :
    let before := fromPlanWithFrameStack input costs round T plan tape
    let after := fromPlanWithMachineRows input costs round T plan tape positive fields
    planView after = planView before ∧ after.1.2 ≤ before.1.2 ∧ planSelectionFee after ≤ planSelectionFee before ∧
      after.2 ≤ before.2+machineRowPlanBudget n width (ChargedPhysicalVertexSolver.rowsCount plan)
        (before.1.2+planSelectionFee before) := by
  let before := fromPlanWithFrameStack input costs round T plan tape
  let count := ChargedPhysicalVertexSolver.rowsCount plan
  let extent := count.bits
  let initial := (AddressedLiveSampleStore.start extent).1
  let logical : BinaryPayloadTrie.Store := ⟨extent,.empty⟩
  let capacity := extent.length+count
  let B := before.1.2.size
  let H := initial.memory.heap.length+count*liveRowSpan n capacity B
  let W := initial.payloadTotal+count*AddressedRowFrameWords.width n B
  have represented : initial.Represents logical := (AddressedLiveSampleStore.start_spec extent).1
  have frameFit : before.1.2.size ≤ B := le_rfl
  have length : logical.next.length ≤ capacity := Nat.le_add_right _ _
  have indexRange : 0+count ≤ value logical.next := by
    simp only [logical,extent,value_bits,Nat.zero_add,le_rfl]
  have indexFits : 0+count ≤ capacity := (Nat.zero_add count).le.trans (Nat.le_add_left _ _)
  obtain ⟨old,_,oldRun,oldResult,_⟩ := fromPlanInArena_spec (B:=B) (D:=capacity) (H:=H) (W:=W)
    input costs round T plan 0 initial logical tape accounted frameFit represented length indexRange indexFits le_rfl le_rfl
  obtain ⟨next,_,nextRun,nextResult,_⟩ := fromPlanWithMachineRowsInArena_spec (B:=B) (D:=capacity) (H:=H) (W:=W)
    input costs round T plan 0 initial logical tape positive fields accounted frameFit represented length indexRange indexFits le_rfl le_rfl
  have matched := fromPlanWithMachineRowsInArena_observe input costs round T plan 0 initial tape positive fields
  simp only [oldRun,nextRun,Option.map_some,Option.some.injEq] at matched
  have choice : planView next.result = planView old.result := congrArg Prod.fst matched
  have work := fromPlanWithMachineRowsInArena_paid input costs round T plan 0 initial tape positive fields
    next old nextRun oldRun
  rw [nextResult,oldResult] at choice work
  exact ⟨choice,work⟩

end DirectedFlowCutGap.PaidVertexSampling
