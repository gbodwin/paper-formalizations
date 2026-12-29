import CalibCompare
namespace GraphRegularity.Gate.Calib
open Machine Addr
inductive State where
  | copy (n u v : ℕ) (m t : Store)
  | count (n : ℕ) (m : Store) (s : Depth.Schedule.State)
  | pick (n k : ℕ) (t : Store) (s : Device)
  | setup (k : ℕ) (t : Store) (s : Addr.State)
  | test (n k : ℕ) (t : Store) (s : Device)
  | done (n k : ℕ) (t m : Store) (skip : Bool)
def step : State → Option State
  | .copy (n+1) u v m t => some (.copy n (u+1) (v+1) m t)
  | .copy 0 u v m t => some (.count u m (.eval v (Depth.start t)))
  | .count n m s =>
    match Depth.Schedule.step s with
    | some y => some (.count n m y)
    | none => match s with
      | .done t k => some (.pick n k t (Gate.start m 1 2))
      | _ => none
  | .pick n k t s =>
    match Gate.step s with
    | some y => some (.pick n k t y)
    | none => match s with
      | .done m z => some (.setup k t (beginAt (init z) 0 n m []))
      | _ => none
  | .setup k t s =>
    match Addr.tick s with
    | some y => some (.setup k t y)
    | none => match s with
      | .done a [] m => some (.test (a .size) k t (Gate.start m 2 0))
      | _ => none
  | .test n k t s =>
    match Gate.step s with
    | some y => some (.test n k t y)
    | none => match s with
      | .done m z => some (.done n k t m z)
      | _ => none
  | _ => none
theorem copy (n u v : ℕ) (m t : Store) :
    Within step (n+1) (.copy n u v m t) (.count (n+u) m (.eval (n+v) (Depth.start t))) := by
  induction n generalizing u v with
  | zero => simp only [zero_add]; exact .one rfl
  | succ n ih =>
    rw [Nat.succ_add n u,Nat.succ_add n v]
    exact .cons rfl (ih _ _)
def cost (n b : ℕ) :=
  let w := width n b
  n+1+(Depth.Schedule.cost n b+(elapsed w 1 2+(bill n b+(elapsed w 2 0+1+1)+1)+1))
def tableE (b : ℕ) (ε : ℚ) := table (Depth.width b) [1,ε]
def limit (n : ℕ) (ε : ℚ) := min n (Depth.Schedule.rounds ε)
theorem run {n b : ℕ} [NeZero n] {A : MatrixQ n} {C ε : ℚ}
    (h : WL.Sized b A) (hc : Cost.Bits b (C:ℝ)) (he : Cost.Bits b (ε:ℝ)) :
    let w := width n b
    let t := tableE b ε
    Within step (cost n b) (.copy n 0 0 (memory w (input A C ε)) t)
      (.done n (limit n ε) t (memory w (seed A (delta A C ε))) (decide (η A C ε ≤ 0))) := by
  intro w t
  let m := memory w (input A C ε)
  let k := limit n ε
  have a := (Depth.Schedule.compute n he).lift (g:=step) (.count n m)
    (by intro x y h; simp only [step,h])
  have d := (initial A ε hc).lift (g:=step) (.pick n k t)
    (by intro x y h; simp only [step,h])
  have g := (build h hc he).lift (g:=step) (.setup k t)
    (by intro x y h; simp only [step,h])
  have j := (finalTest h hc he).lift (g:=step) (.test n k t)
    (by intro x y h; simp only [step,h])
  exact (copy n 0 0 m t).trans (a.trans (.cons rfl (d.trans
    (.cons rfl (g.trans (.cons rfl (j.trans (.one rfl))))))))
end GraphRegularity.Gate.Calib
