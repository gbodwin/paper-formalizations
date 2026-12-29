import LevelMask
namespace GraphRegularity.Gate.Level
variable {w i : ℕ} {l s : List ℚ} {t : ℚ}

theorem maskT (h : Sized w (0::(l ++ s))) (u : Addr.At (0::(l ++ s)) i t) :
    let m := table w (0::(l ++ s))
    let N := (0::(l ++ s)).length
    Within Mask.step (l.length*Mask.per w N+Mask.per w N)
      (.walk m i l.length 0 [] false)
      (.done m i l.length (Mask.bits l t) (decide (t ∈ l.drop i ∨ t ≤ 0))) := by
  intro m N
  have a := Mask.walk h u _ le_rfl 0 [] false
  simp only [List.take_length,List.append_nil,zero_add,Bool.false_or] at a
  have z := (Pair.run h u (j := 0) (y := 0) rfl).lift (g := Mask.step)
    (.zero l.length (Mask.bits l t) (decide (t ∈ l.drop i)))
    (by intro i j e; simp only [Mask.step,e])
  rw [show decide (t ∈ l.drop i ∨ t ≤ 0) =
    (decide (t ∈ l.drop i) || decide (t ≤ 0)) by apply Bool.eq_iff_iff.mpr; simp]
  exact a.trans (.cons rfl (z.trans (.one rfl)))

inductive State where
  | copy (m : Store) (n i j : ℕ)
  | next (m : Store) (i j : ℕ) (d : Rows)
  | mask (d : Rows) (s : Mask.State)
  | emit (m : Store) (i j : ℕ) (skip : Bool) (s : Key.Write.State)
  | done (m : Store) (n : ℕ) (d : Rows)
def step : State → Option State
  | .copy m (n+1) i j => some (.copy m n (i+1) (j+1))
  | .copy m 0 i j => some (.next m i j [])
  | .next m 0 j d => some (.done m j d)
  | .next m (i+1) j d => some (.mask d (.walk m (i+1) j 0 [] false))
  | .mask d s =>
    match Mask.step s with
    | some t => some (.mask d t)
    | none => match s with
      | .done m (i+1) j x b => some (.emit m i j b (.copy x d []))
      | _ => none
  | .emit m i j b s =>
    match Key.Write.step b s with
    | some t => some (.emit m i j b t)
    | none => match s with
      | .done [] d => some (.next m i j d)
      | _ => none
  | _ => none
def per (w N n : ℕ) := n*Mask.per w N+Mask.per w N+(Key.Write.time n+1+1)+1
theorem one (h : Sized w (0::(l ++ s))) (u : Addr.At (0::(l ++ s)) (i+1) t) (d : Rows) :
    let m := table w (0::(l ++ s))
    let skip := decide (t ∈ l.drop (i+1) ∨ t ≤ 0)
    Within step (per w (0::(l ++ s)).length l.length)
      (.next m (i+1) l.length d)
      (.next m i l.length (if skip then d else row (Mask.bits l t) ++ d)) := by
  intro m skip
  have x := (maskT h u).lift (g := step) (.mask d)
    (by intro i j e; simp only [step,e])
  have y := (Key.Write.key skip (Mask.bits l t) d).lift (g := step) (.emit m i l.length skip)
    (by intro i j e; simp only [step,e])
  rw [show (Mask.bits l t).length = l.length by simp [Mask.bits]] at y
  exact .cons rfl (x.trans (.cons rfl ((Within.exactT y).trans (.one rfl))))
end GraphRegularity.Gate.Level
