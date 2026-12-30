import OnlineReachabilityPreservers.OfflineNativeGreedy

/-! One input word and one clean output word for the full greedy pass. -/
namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable {n : ℕ}

def divider : Symbol := .inl ()

def encode (G qs : List (Arc n)) : Word :=
  (queue qs).reverse ++ divider :: graphWord G

theorem rows_complete (G : List (Arc n)) :
    G.length ≤ (rows G).length ∧ divider ∉ rows G := by
  induction G with
  | nil => exact ⟨le_rfl,by simp [rows]⟩
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    constructor
    · simp only [rows,List.length_append,List.length_cons,List.length_replicate]
      omega
    · simpa [rows,divider,token,flag] using ih.2

theorem size_input (G qs : List (Arc n)) :
    n+G.length+qs.length+2 ≤ (encode G qs).length := by
  have g := (rows_complete G).1
  have q := (rows_complete qs).1
  simp only [encode,queue,graphWord,List.length_append,List.length_cons,List.length_reverse,
    List.length_nil,headLength]
  omega

abbrev Outer := Fin 4 ⊕ Label sorter batch
abbrev RV := Reg sorter batch
private abbrev rest := idle sorter batch
private def tag : StackMachineTag Symbol Symbol (Label sorter batch) Outer RV RV where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .inr
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def splitInput : StackPrefixMove Port Symbol Outer RV where
  source := c 5
  destination := a 1
  apart := by decide
  delimiter := some divider
  insert := []
  again := .inl 0
  after := some (.inr machine.main)
  initial := rest
  record := fun x => (x,sorter.init,batch.init,D.initialState)
  read := Prod.fst
  read_record _ := rfl

private def clearTape (port : Port) (l : Outer) (after : Option Outer) : Program Port Symbol Outer RV :=
  pop port (fun _ x => (x,sorter.init,batch.init,D.initialState)) <|
    branch (fun r => r.1.isSome) (load (fun _ => rest) (goto fun _ => l))
      (load (fun _ => rest) (after.elim halt fun k => goto fun _ => k))

def outerCode : Outer → Program Port Symbol Outer RV
  | .inl 0 => splitInput.code
  | .inl 1 => clearTape (d 0) (.inl 1) (some (.inl 2))
  | .inl 2 => clearTape (a 0) (.inl 2) (some (.inl 3))
  | .inl _ => clearTape (a 1) (.inl 3) none
  | .inr l => tag.returningStatement (.inl 1) (program sorter batch l)

abbrev greedy : FinTM2 where
  K := Port
  k₀ := c 5
  k₁ := a 2
  Γ _ := Symbol
  Λ := Outer
  σ := RV
  main := .inl 0
  initialState := rest
  m := outerCode

private def state (l : Option Outer) (f : Frame) : greedy.Cfg := ⟨l,rest,tapes f⟩
private abbrev Eval (s t : greedy.Cfg) (k : ℕ) := EvalsToInTime greedy.step s (some t) k

private def thenRun {s t u : greedy.Cfg} {k m : ℕ} (a : Eval s t k) (b : Eval t u m) :
    Eval s u (k+m) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ a b

private def startRun (G qs : List (Arc n)) :
    Eval (initList greedy (encode G qs)) (state (some (.inr machine.main)) (beginState G qs))
      ((queue qs).length+1) := by
  let f : Frame := {raw := encode G qs}
  have valid : divider ∉ queue qs := by
    rw [queue,List.mem_append]
    exact fun h => h.elim (rows_complete qs).2 (by simp [divider])
  have ok : ∀ v ∈ (queue qs).reverse, splitInput.accept (some v) = true := by
    intro v hv
    have ne : v ≠ divider := by rintro rfl; exact valid (List.mem_reverse.mp hv)
    simpa only [StackPrefixMove.accept,splitInput,decide_eq_true_eq,ne_eq,Option.some.injEq] using ne
  have run := splitInput.run (host := outerCode) rfl (queue qs).reverse
    (divider :: graphWord G) (tapes f) rfl ok rfl
  have init : initList greedy (encode G qs) = state (some (.inl 0)) f := by
    apply congrArg (TM2.Cfg.mk (some (Sum.inl 0 : Outer)) rest)
    funext i
    rcases i with j|j|j|j <;> fin_cases j <;> rfl
  have shape : splitInput.afterTapes (queue qs).reverse (divider :: graphWord G) (tapes f) =
      tapes (beginState G qs) := by
    change Function.update (Function.update (tapes f) (a 1) ([] ++ (queue qs).reverse.reverse ++ []))
      (c 5) (graphWord G) = _
    rw [List.reverse_reverse,List.nil_append,List.append_nil,set_demands]
    funext i
    rcases i with j|j|j|j <;> fin_cases j <;> rfl
  rw [shape,List.length_reverse] at run
  rw [init]
  exact run

private def clear1 (s : Frame) (w : Word) :
    Eval (state (some (.inl 1)) {s with base := w}) (state (some (.inl 2)) {s with base := []}) (w.length+1) := by
  induction w with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨(some (.inl 2)),rest,Function.update (tapes {s with base := []}) (d 0) []⟩ : greedy.Cfg) = _
    rw [set_base]
    rfl
  | cons x w ih =>
    have one : Eval (state (some (.inl 1)) {s with base := x::w})
        (state (some (.inl 1)) {s with base := w}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some (.inl 1),rest,Function.update (tapes {s with base := x::w}) (d 0) w⟩ : greedy.Cfg) = _
      rw [set_base]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using thenRun one ih

private def clear2 (s : Frame) (w : Word) :
    Eval (state (some (.inl 2)) {s with header := w}) (state (some (.inl 3)) {s with header := []}) (w.length+1) := by
  induction w with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨(some (.inl 3)),rest,Function.update (tapes {s with header := []}) (a 0) []⟩ : greedy.Cfg) = _
    rw [set_header]
    rfl
  | cons x w ih =>
    have one : Eval (state (some (.inl 2)) {s with header := x::w})
        (state (some (.inl 2)) {s with header := w}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some (.inl 2),rest,Function.update (tapes {s with header := x::w}) (a 0) w⟩ : greedy.Cfg) = _
      rw [set_header]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using thenRun one ih

private def clear3 (s : Frame) (w : Word) :
    Eval (state (some (.inl 3)) {s with demands := w}) (state none {s with demands := []}) (w.length+1) := by
  induction w with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨none,rest,Function.update (tapes {s with demands := []}) (a 1) []⟩ : greedy.Cfg) = _
    rw [set_demands]
    rfl
  | cons x w ih =>
    have one : Eval (state (some (.inl 3)) {s with demands := x::w})
        (state (some (.inl 3)) {s with demands := w}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some (.inl 3),rest,Function.update (tapes {s with demands := x::w}) (a 1) w⟩ : greedy.Cfg) = _
      rw [set_demands]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using thenRun one ih

noncomputable section

open Polynomial

def tapeClock : Polynomial ℕ := greedyClock + Polynomial.C 4*X + Polynomial.C 4

private theorem translated (l : Option (Label sorter batch)) (f : Frame) :
    tag.returningConfiguration (.inl 1) (cfg sorter batch l f) =
      state (some ((l.map Sum.inr).getD (.inl 1))) f := by
  change (⟨some ((l.map Sum.inr).getD (.inl 1)),rest,fun i => (tapes f i).map id⟩ : greedy.Cfg) = _
  simp only [List.map_id]
  rfl

/-- The full pass on one word, with every other tape empty at halt. -/
def tapeRun (G qs : List (Arc n)) :
    TM2OutputsInTime greedy (encode G qs) (some (rows (result G qs))) (tapeClock.eval (encode G qs).length) := by
  have core := tag.evaluationReturning (.inl 1) (base := program sorter batch) (host := outerCode)
    (fun _ => rfl) (nativeRun G qs)
  rw [translated,translated] at core
  have first := thenRun (startRun G qs) core
  let x := endState G qs
  let y := {x with base := []}
  let z := {y with header := []}
  have clean := thenRun (thenRun (clear1 x (bits G qs)) (clear2 y (prefixWord n).reverse)) (clear3 z (queue qs))
  have all := thenRun first clean
  have halt : state none {z with demands := []} = haltList greedy (rows (result G qs)) := by
    apply congrArg (TM2.Cfg.mk (none : Option Outer) rest)
    funext i
    rcases i with j|j|j|j <;> fin_cases j <;> rfl
  rw [halt] at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have le : greedyClock.eval (n+G.length+qs.length+2) ≤ greedyClock.eval (encode G qs).length :=
    monoClock greedyClock (size_input G qs)
  have inputSize := size_input G qs
  have q : (queue qs).length ≤ (encode G qs).length := by
    rw [encode,List.length_append,List.length_reverse]
    exact Nat.le_add_right _ _
  simp only [tapeClock,eval_add,eval_mul,eval_C,eval_X,flagsLength,List.length_reverse,headLength]
  omega

end
end OnlineReachabilityPreservers.OfflineController
