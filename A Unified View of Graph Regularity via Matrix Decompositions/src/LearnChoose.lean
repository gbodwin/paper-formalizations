import LearnSeed
namespace GraphRegularity.Gate.LearnRun.Choose
open Machine Addr Orbit Cost
inductive State where
  | price (m : Store) (s : S)
  | sign (n : ℕ) (m h : Store) (s : Axis.Sign.State)
  | count (m : Store) (s : Select.Count)
  | zero (k : ℕ) (m : Store) (s : S)
  | loop (s : Train.State)
  | flat (m : Store) (s : S)
  | done (n : ℕ) (m h y : Store)
def step : State → Option State
  | .price m s =>
    match Addr.step s with
    | some t => some (.price m t)
    | none => match s with
      | .go [] r ⟨h,[],p⟩ [] => some (.sign (r .size) m h (.scan p false))
      | _ => none
  | .sign n m h s =>
    match Axis.Sign.step s with
    | some t => some (.sign n m h t)
    | none => match s with
      | .done _ true => some (.count m (Train.start n h))
      | .done _ false => some (.flat m (Train.makeSeed true n h))
      | _ => none
  | .count m s =>
    match Select.count s with
    | some t => some (.count m t)
    | none => match s with
      | .done n h k => some (.zero k m (Train.makeSeed false n h))
      | _ => none
  | .zero k m s =>
    match Addr.step s with
    | some t => some (.zero k m t)
    | none => match s with
      | .go [] r ⟨h,[],x⟩ [] => some (.loop (.next k (r .size) m h x))
      | _ => none
  | .loop s =>
    match Train.step s with
    | some t => some (.loop t)
    | none => match s with
      | .done n m h none => some (.flat m (Train.makeSeed true n h))
      | .done n m h (some y) => some (.done n m h y)
      | _ => none
  | .flat m s =>
    match Addr.step s with
    | some t => some (.flat m t)
    | none => match s with
      | .go [] r ⟨h,[],y⟩ [] => some (.done (r .size) m h y)
      | _ => none
  | _ => none
variable {n j b : ℕ} {M : MatrixQ n} {P : ℚ}
def beginWith (n : ℕ) (h m : Store) := State.price m (Train.probe n h)
def fallback (n w : ℕ) := Train.initCost n w+1
theorem flat (hn : n ≤ b) (j : ℕ) (P : ℚ) (m : Store) :
    let w := precision n b
    let h := header w n j P
    Within step (fallback n w) (.flat m (Train.makeSeed true n h)) (.done n m h (vcode w (uniform n))) := by
  intro w h
  have a := (Train.initial hn j P true).lift (g:=step) (.flat m)
    (by intro i t e;simp only [step,e])
  exact a.trans (.one rfl)
def attempt (n b j : ℕ) :=
  let w := Pass.width n b
  let k := innerBudget n j
  Train.budget n w k + (Train.initCost n w+(Train.time n b k+(fallback n w+1)+1)+1)
theorem run [NeZero n] (h : WL.Budget n j (maxScore n j) b) (hm : WL.Sized b M)
    (hP : Bits b (P:ℝ)) :
    let w := Pass.width n b
    let m := mcode w M
    let a := header w n j P
    let x := (train (order n) M P j (innerBudget n j) 0).1
    Within step (attempt n b j) (.count m (Train.start n a))
      (.done n m a (vcode w (x.getD (uniform n)))) := by
  intro w m a x
  have l := Pass.reserve n b
  have c := (Train.count (h.hn.trans l) (h.hj.trans l) P).lift (g:=step) (.count m)
    (by intro i t e;simp only [step,e])
  have u := (Train.initial (h.hn.trans l) j P false).lift (g:=step) (.zero (innerBudget n j) m)
    (by intro i t e;simp only [step,e])
  have g := (Train.loop h hm hP (innerBudget n j) 0 0 (fun i => ⟨0,le_rfl,by simp⟩)
    (by rw [zero_add];exact le_rfl)).lift (g:=step) State.loop (by intro i t e;simp only [step,e])
  refine c.trans (.cons rfl (u.trans (.cons rfl (g.trans ?_))))
  change Within step (fallback n w+1) (.loop (.done n m a (x.map (vcode w)))) _
  cases x with
  | none => exact .cons rfl (flat (h.hn.trans l) j P m)
  | some y => exact (Within.one (f:=step) (x:=.loop (.done n m a (some (vcode w y)))) rfl).mono (Nat.le_add_left _ _)
end GraphRegularity.Gate.LearnRun.Choose
