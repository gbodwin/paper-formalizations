import OnlineReachabilityPreservers.IndexSensitive
import OnlineReachabilityPreservers.SteinerStackTagging

/-! Algorithms 4–5. The positive base and zero-based arrival index suffice for
the exact dyadic quota in the index-sensitive assignment. -/

namespace OnlineReachabilityPreservers.NativeIndexQuota
open StateTransition Turing Turing.TM2.Stmt

inductive Label where
  | read | test | grow | finish
  deriving DecidableEq

instance : Fintype Label where
  elems := {.read,.test,.grow,.finish}
  complete l := by cases l <;> decide

private abbrev Code := StackMachineTag.Program (Fin 3) Bool Label (Option Bool)
private def jump (l : Label) : Code := load (fun _ => none) (goto fun _ => l)
private def stop : Code := load (fun _ => none) halt

/-- Each successful comparison moves one quota unit to stack 2. If the quota
runs out first, recover the original need and double the quota. -/
def program : Label → Code
  | .read => pop 0 (fun _ x => x) <|
      branch (fun r => r.getD false) (push 1 (fun _ => true) (jump .read)) (jump .test)
  | .test => peek 0 (fun _ x => x) <|
      branch Option.isSome
        (pop 1 (fun _ x => x) <| branch Option.isSome
          (pop 0 (fun _ _ => none) (push 2 (fun _ => true) (jump .test)))
          (jump .grow))
        (jump .finish)
  | .grow => pop 2 (fun _ x => x) <| branch Option.isSome
      (push 0 (fun _ => false) <| push 1 (fun _ => true) <| push 1 (fun _ => true) (jump .grow))
      (jump .test)
  | .finish => pop 2 (fun _ x => x) <| branch Option.isSome
      (push 1 (fun _ => true) (jump .finish)) stop

abbrev machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Label
  σ := Option Bool
  initialState := none
  main := .read
  m := program

abbrev quota (q : ℕ) := List.replicate q true
abbrev need (i : ℕ) := List.replicate i false
def input (base i : ℕ) := quota base ++ false :: need (i+1)

private def cfg (l : Option Label) (w : List Bool) (q r : ℕ) : machine.Cfg :=
  ⟨l,none,![w,quota q,quota r]⟩
private abbrev atStep (l : Label) (i q r : ℕ) := cfg (some l) (need i) q r
private abbrev Run (s t : machine.Cfg) (k : ℕ) :=
  EvalsToInTime machine.step s (some t) k

private def seqRun {s t u : machine.Cfg} {k m : ℕ} (a : Run s t k) (b : Run t u m) :
    Run s u (k+m) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ a b

private def one {s : machine.Cfg} {l : Option Label} {w : List Bool} {q r : ℕ}
    (h : machine.step s = some (cfg l w q r)) : Run s (cfg l w q r) 1 :=
  ⟨⟨1,h⟩,le_rfl⟩

private def readRun (b i q : ℕ) :
    Run (cfg (some .read) (input b i) q 0) (atStep .test (i+1) (q+b) 0) (b+1) := by
  induction b generalizing q with
  | zero =>
    apply one
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some Label.test) (none : Option Bool))
    funext k
    fin_cases k <;> rfl
  | succ b ih =>
    have step : Run (cfg (some .read) (input (b+1) i) q 0)
        (cfg (some .read) (input b i) (q+1) 0) 1 := by
      apply one
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some Label.read) (none : Option Bool))
      funext k
      fin_cases k <;> rfl
    simpa only [Nat.add_assoc,Nat.add_comm 1] using seqRun step (ih (q+1))

private def scan (k i q r : ℕ) :
    Run (atStep .test (i+k) (q+k) r) (atStep .test i q (r+k)) k := by
  induction k generalizing r with
  | zero => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ k ih =>
    have step : Run (atStep .test (i+k+1) (q+k+1) r)
        (atStep .test (i+k) (q+k) (r+1)) 1 := by
      apply one
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some Label.test) (none : Option Bool))
      funext j
      fin_cases j <;> rfl
    simpa only [Nat.add_assoc,Nat.add_comm 1] using seqRun step (ih (r+1))

private def doubleRun (k i q : ℕ) :
    Run (atStep .grow i q k) (atStep .test (i+k) (q+2*k) 0) (k+1) := by
  induction k generalizing i q with
  | zero =>
    rw [Nat.mul_zero]
    apply one
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some Label.test) (none : Option Bool))
    funext j
    fin_cases j <;> rfl
  | succ k ih =>
    have step : Run (atStep .grow i q (k+1)) (atStep .grow (i+1) (q+2) k) 1 := by
      apply one
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some Label.grow) (none : Option Bool))
      funext j
      fin_cases j <;> rfl
    have all := seqRun step (ih (i+1) (q+2))
    rw [show i+1+k = i+(k+1) by omega,show q+2+2*k=q+2*(k+1) by omega,
      show 1+(k+1) = k+1+1 by omega] at all
    exact all

private def finishRun (k q : ℕ) :
    Run (atStep .finish 0 q k) (cfg none [] (q+k) 0) (k+1) := by
  induction k generalizing q with
  | zero =>
    apply one
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option Label) (none : Option Bool))
    funext j
    fin_cases j <;> rfl
  | succ k ih =>
    have step : Run (atStep .finish 0 q (k+1)) (atStep .finish 0 (q+1) k) 1 := by
      apply one
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some Label.finish) (none : Option Bool))
      funext j
      fin_cases j <;> rfl
    simpa only [Nat.add_assoc,Nat.add_comm 1] using seqRun step (ih (q+1))

private def miss (i q : ℕ) (short : q < i) :
    Run (atStep .test i q 0) (atStep .test i (2*q) 0) (2*q+2) := by
  let t := i-q-1
  have he : i=t+1+q := by unfold t; omega
  have step : Run (atStep .test (t+1) 0 q) (atStep .grow (t+1) 0 q) 1 := by
    apply one
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some Label.grow) (none : Option Bool))
    funext j
    fin_cases j <;> rfl
  have a := scan q (t+1) 0 0
  rw [Nat.zero_add] at a
  have all := seqRun (seqRun a step) (doubleRun q (t+1) 0)
  rw [Nat.zero_add,←he,show q+1+(q+1)=2*q+2 by omega] at all
  exact all

private def hit (i q : ℕ) (covered : i ≤ q) :
    Run (atStep .test i q 0) (cfg none [] q 0) (2*i+2) := by
  have step : Run (atStep .test 0 (q-i) i) (atStep .finish 0 (q-i) i) 1 := by
    apply one
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some Label.finish) (none : Option Bool))
    funext j
    fin_cases j <;> rfl
  have a := scan i 0 (q-i) 0
  rw [Nat.zero_add,Nat.sub_add_cancel covered] at a
  have all := seqRun (seqRun a step) (finishRun i (q-i))
  rw [Nat.sub_add_cancel covered,show i+1+(i+1)=2*i+2 by omega] at all
  exact all

def answer (base i : ℕ) := dyadicQuota base (indexLevel base i)

/-- A failed round costs at most four transitions per newly created quota unit. -/
private def levels (base i : ℕ) (pos : 0 < base) (fuel level : ℕ)
    (before : level ≤ indexLevel base i) (enough : indexLevel base i ≤ level+fuel) :
    Run (atStep .test (i+1) (dyadicQuota base level) 0) (cfg none [] (answer base i) 0)
      (4*(answer base i - dyadicQuota base level)+2*(i+1)+2) := by
  induction fuel generalizing level with
  | zero =>
    have e : level = indexLevel base i := by omega
    rw [e]
    simpa only [answer,Nat.sub_self,Nat.mul_zero,Nat.zero_add] using
      hit (i+1) _ (indexLevel_covers pos i)
  | succ fuel ih =>
    by_cases h : i+1 ≤ dyadicQuota base level
    · have e := le_antisymm before (indexLevel_le_of_cover pos h)
      rw [e]
      simpa only [answer,Nat.sub_self,Nat.mul_zero,Nat.zero_add] using hit (i+1) _ (indexLevel_covers pos i)
    · have next : level+1 ≤ indexLevel base i := by
        apply Nat.succ_le_of_lt
        refine lt_of_le_of_ne before ?_
        intro e
        exact h (e.symm ▸ indexLevel_covers pos i)
      have tailRun := ih (level+1) next (by omega)
      have bound : dyadicQuota base (level+1) ≤ answer base i :=
        Nat.mul_le_mul_left base (Nat.pow_le_pow_right (by decide) next)
      rw [dyadicQuota_succ] at tailRun bound
      have all := seqRun (miss (i+1) _ (Nat.lt_of_not_ge h)) tailRun
      have nonzero : 0 < dyadicQuota base level := Nat.mul_pos pos (by positivity)
      refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
      omega

/-- Single-input FinTM2. One delimiter separates the unary base from i+1.
The unique output stack holds precisely the first quota covering i+1. -/
noncomputable def nativeRun (base i : ℕ) (pos : 0 < base) :
    TM2OutputsInTime machine (input base i) (some (quota (answer base i)))
      (10*(input base i).length) := by
  have enough : indexLevel base i ≤ 0+(i+1) :=
    (indexLevel_le_log2_succ pos i).trans (by have := Nat.log2_le_self i; omega)
  have loop := levels base i pos (i+1) 0 (Nat.zero_le _) enough
  rw [show dyadicQuota base 0 = base by simp [dyadicQuota]] at loop
  have init := readRun base i 0
  rw [Nat.zero_add] at init
  have all := seqRun init loop
  have start : cfg (some .read) (input base i) 0 0 = initList machine (input base i) := by
    apply congrArg (TM2.Cfg.mk (some Label.read) (none : Option Bool))
    funext j
    fin_cases j <;> rfl
  have finish : cfg none [] (answer base i) 0 = haltList machine (quota (answer base i)) := by
    apply congrArg (TM2.Cfg.mk (none : Option Label) (none : Option Bool))
    funext j
    fin_cases j <;> rfl
  rw [start,finish] at all
  have cap : answer base i ≤ max base (2*(i+1)) := by
    simpa only [answer,Nat.add_sub_cancel] using finalQuota_le pos (p := i+1) (Nat.succ_pos i)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [input,quota,need,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem path_eq {V : Type*} [LinearOrder V] (choose : PathRule V) (Q : Finset (V × V))
    (base : ℕ) (F : ℕ → ℕ) (i : ℕ) (d : V × V) :
    knownBudgetPath choose Q (answer base i) (F (answer base i)) d =
      indexSensitivePath choose Q base F i d := rfl

end OnlineReachabilityPreservers.NativeIndexQuota
