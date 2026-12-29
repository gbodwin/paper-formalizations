import LevelCompare
namespace GraphRegularity.Gate.Level.Mask
inductive State where
  | walk (m : Store) (i j k : ℕ) (x : Tape) (b : Bool)
  | cmp (k : ℕ) (x : Tape) (b : Bool) (s : Pair.State)
  | zero (k : ℕ) (x : Tape) (b : Bool) (s : Pair.State)
  | done (m : Store) (i k : ℕ) (x : Tape) (skip : Bool)
def step : State → Option State
  | .walk m i 0 k x b => some (.zero k x b (Pair.init m i 0))
  | .walk m i (j+1) k x b => some (.cmp k x b (Pair.init m i (j+1)))
  | .cmp k x b s =>
    match Pair.step s with
    | some t => some (.cmp k x b t)
    | none => match s with
      | .done m i (j+1) v z => some (.walk m i j (k+1) (v::x) (b || z))
      | _ => none
  | .zero k x b s =>
    match Pair.step s with
    | some t => some (.zero k x b t)
    | none => match s with
      | .done m i 0 v _ => some (.done m i k x (b || v))
      | _ => none
  | _ => none
def bits (l : List ℚ) (t : ℚ) := l.map fun y => decide (t ≤ y)
theorem mem (i : ℕ) (l : List ℚ) (t v : ℚ) :
    (t ∈ (l ++ [v]).drop i) ↔ t ∈ l.drop i ∨ (i < l.length+1 ∧ t = v) := by
  by_cases h : i ≤ l.length
  · simp [List.drop_append_of_le_length h,Nat.lt_succ_of_le h]
  · rw [List.drop_eq_nil_of_le (by simp; omega),List.drop_eq_nil_of_le (by omega)]
    simp; omega
def per (w N : ℕ) := Pair.time w N + 1 + 1
variable {w i : ℕ} {l s : List ℚ} {t : ℚ}
theorem walk (h : Sized w (0::(l ++ s))) (u : Addr.At (0::(l ++ s)) i t)
    (j : ℕ) (hj : j ≤ l.length) (k : ℕ) (x : Tape) (b : Bool) :
    let m := table w (0::(l ++ s))
    Within step (j*per w (0::(l ++ s)).length) (.walk m i j k x b)
      (.walk m i 0 (k+j) (bits (l.take j) t ++ x)
        (b || decide (t ∈ (l.take j).drop i))) := by
  intro m
  induction j generalizing k x b with
  | zero => simp only [zero_mul,List.take_zero,List.drop_nil,List.not_mem_nil,decide_false,
      Bool.or_false]; exact .exactT (.refl _)
  | succ j ih =>
    have a : j < l.length := hj
    have e : Addr.At (0::(l ++ s)) (j+1) l[j] := by simp [Addr.At,List.getElem?_append_left a]
    have p := (Pair.run h u e).lift (g := step) (.cmp k x b)
      (by intro i j f; simp only [step,f])
    have g := ih a.le (k+1) (decide (t ≤ l[j])::x) (b || decide (i < j+1 ∧ t = l[j]))
    have y : (b || decide (i < j+1 ∧ t = l[j]) || decide (t ∈ (l.take j).drop i)) =
        (b || decide (t ∈ (l.take (j+1)).drop i)) := by
      rw [List.take_succ_eq_append_getElem a]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq,mem,List.length_take_of_le a.le]
      tauto
    rw [y] at g
    rw [Nat.succ_mul,Nat.add_comm (j * _),show k+(j+1) = k+1+j by omega,
      List.take_succ_eq_append_getElem a,bits,List.map_append,List.append_assoc]
    rw [List.take_succ_eq_append_getElem a] at g
    have z : Within step (per w (0::(l ++ s)).length) (.walk m i (j+1) k x b)
        (.walk m i j (k+1) (decide (t ≤ l[j])::x) (b || decide (i < j+1 ∧ t = l[j]))) :=
      .cons rfl (p.trans (.one rfl))
    exact z.trans g
end GraphRegularity.Gate.Level.Mask
