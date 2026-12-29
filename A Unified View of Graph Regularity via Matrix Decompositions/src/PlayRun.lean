import PivotRun
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Quad
variable {n : ℕ}
abbrev DistQ (n : ℕ) := Fin n → ℚ
def view (a : Vector ℚ n) : DistQ n := fun i => a[i]
@[noinline] def distArray (x : DistQ n) := Vector.ofFn x
theorem view_eq (x : DistQ n) : view (distArray x) = x := by funext i; simp [view,distArray]
def uniform (n : ℕ) : DistQ n := fun _ => 1/n
def playQ (x : DistQ n) : DistQ n :=
  let s := ∑ i, x i
  if 0 < s then (fun i => x i/s) else uniform n

def stepQ (x p a : DistQ n) :=
  let s := ⌈∑ i, p i * a i⌉₊
  (fun i => max 0 (x i + (a i - s)))

theorem uniform_eq (n : ℕ) : pack (uniform n) = Learn.unif (Fin n) := by
  funext i; simp [pack,uniform,Learn.unif]

theorem play_eq (x : DistQ n) : pack (playQ x) = Learn.play (pack x) := by
  have e : mass (pack x) = ((∑ i, x i:ℚ):ℝ) := by simp [pack,mass]
  unfold playQ Learn.play
  dsimp only
  simp only [e,Rat.cast_pos]
  split
  · funext i; rw [Learn.normed,e]; simp only [pack,Rat.cast_div]
  · exact uniform_eq _

theorem step_eq (x p a : DistQ n) (h : pack p = Learn.play (pack x)) :
    pack (stepQ x p a) = Learn.update (pack x) (pack a) := by
  funext i
  have e : Learn.ev (Learn.play (pack x)) (pack a) = ((∑ i, p i * a i:ℚ):ℝ) := by
    rw [← h]; simp [Learn.ev,pack]
  have ce (q : ℚ) : ⌈(q:ℝ)⌉₊ = ⌈q⌉₊ := by
    apply le_antisymm <;> apply Nat.ceil_le.mpr
    · exact_mod_cast Nat.le_ceil q
    · exact_mod_cast Nat.le_ceil (q:ℝ)
  rw [Learn.update,e,ce,stepQ]
  simp [pack]

def scaledQ (P : ℚ) (j : ℕ) (p : DistQ n) := fun i => P * (j*p i+uniform n i)

theorem scaled_eq (P : ℚ) (j : ℕ) (p : DistQ n) :
    pack (scaledQ P j p) = scaled P j (pack p) := by
  funext i
  simp [scaledQ,scaled,pack,uniform,Learn.unif]

def payout (j : ℕ) (v : VecQ n) : DistQ n :=
  let a := fun i => v (true,i)^2 + v (false,i)^2
  let m := ∑ i, a i
  (fun i => ⌊(4*n*j:ℕ)*(a i/m)⌋₊)

theorem payout_eq (j : ℕ) (v : VecQ n) (i : Fin n) :
    (payout j v i:ℝ) = (⌊Quad.bound (Fin n) j * Quad.dist (pack v) i⌋₊:ℝ) := by
  simp only [payout,Quad.bound,Fintype.card_fin,Quad.dist,Quad.sq,mass,pack]
  rw [← DPTime.floor_transfer]
  simp

abbrev Axes (n : ℕ) := List (Bool × Fin n)
def Compatible (l : Axes n) :=
  (l.map unitVec).map pack = Pivot.Form.axes (Bool × Fin n)

theorem exists_order (n : ℕ) : ∃ l : Axes n, Compatible l ∧ l.length = 2*n := by
  classical
  refine ⟨Finset.univ.toList,?_,by simp⟩
  simp only [Compatible,List.map_map,Function.comp_def,unit_cast,Pivot.Form.axes,Cost.axis]

@[noinline] def playArray (x : DistQ n) :=
  let s := ∑ i, x i
  if 0 < s then distArray (fun i => x i/s) else distArray (uniform n)

@[noinline] def stepArray (x p a : DistQ n) :=
  let s := ⌈∑ i, p i * a i⌉₊
  distArray (fun i => max 0 (x i + (a i - s)))

@[noinline] def payArray (j : ℕ) (v : VecQ n) :=
  let a := view (distArray fun i => v (true,i)^2 + v (false,i)^2)
  let m := ∑ i, a i
  distArray (fun i => ⌊(4*n*j:ℕ)*(a i/m)⌋₊)

theorem playView (x : DistQ n) : view (playArray x) = playQ x := by
  unfold playArray playQ; dsimp only; split <;> exact view_eq _
theorem stepView (x p a : DistQ n) : view (stepArray x p a) = stepQ x p a := view_eq _
theorem payView (j : ℕ) (v : VecQ n) : view (payArray j v) = payout j v := by
  simp only [payArray,payout,view_eq]

def testQ (l : Axes n) (M : MatrixQ n) (P : ℚ) (j : ℕ) (p : DistQ n) :=
  eliminate M (view (distArray (scaledQ P j p))) (2*n) (l.map unitVec)

theorem test_eq {l : Axes n} (hl : Compatible l)
    (M : MatrixQ n) (P : ℚ) (j : ℕ) (p : DistQ n) :
    (testQ l M P j p).1.map pack = check (pack M) P j (pack p) := by
  rw [testQ,view_eq,eliminate_eq,scaled_eq,show (l.map unitVec).map pack = _ from hl,
    check,Pivot.Form.witness,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

def blendQ (p : DistQ n) (j : ℕ) := (fun i => (j*p i+uniform n i)/(j+1))
theorem blend_eq (p : DistQ n) (j : ℕ) : pack (blendQ p j) = blend j (pack p) := by
  funext i; simp [blendQ,pack,blend,uniform,Learn.unif]

variable (l : Axes n) (M : MatrixQ n) (P : ℚ) (j : ℕ)
/-- Keep the witness of a failed test for its reward. The per-round counts
cover play, scaling, reward, clipping, comparisons and arithmetic on indices. -/
def train : ℕ → DistQ n → Timed (Option (DistQ n))
  | 0,_ => (none,0)
  | k+1,x =>
    let z := view (playArray x)
    let d := testQ l M P j z
    match d.1 with
    | none => (some (blendQ z j),d.2+12*n+6)
    | some v =>
      let rest := train k (view (stepArray x z (view (payArray j v))))
      (rest.1,d.2+24*n+10+rest.2)

def roundCost (n : ℕ) := 2*n*stage n+24*n+10

theorem train_le (hlen : l.length ≤ 2*n) (k : ℕ) (x : DistQ n) :
    (train l M P j k x).2 ≤ k*roundCost n := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h : (testQ l M P j (playQ x)).2 ≤ 2*n*stage n :=
      eliminate_le _ _ _ _ (by rw [List.length_map]; exact hlen)
    rw [Nat.succ_mul k,train]
    simp only [playView,stepView,payView]
    split
    · unfold roundCost; omega
    · rename_i v _
      have g := ih (stepQ x (playQ x) (payout j v))
      have b : (testQ l M P j (playQ x)).2+24*n+10 ≤ roundCost n := Nat.add_le_add_right (Nat.add_le_add_right h _) _
      exact (Nat.add_le_add b g).trans_eq (add_comm _ _)

theorem train_eq (hl : Compatible l) (k : ℕ) (x : DistQ n) :
    (train l M P j k x).1.map pack =
    (Cost.visit (Cost.advance (pay (pack M) P j))
      (fun s => if check (pack M) P j (Learn.play s) = none then some (blend j (Learn.play s)) else none)
      k (pack x)).1 := by
  classical
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have e := test_eq hl M P j (playQ x)
    rw [play_eq] at e
    rw [train,Cost.visit,← e]
    simp only [playView,stepView,payView]
    cases h : (testQ l M P j (playQ x)).1 with
    | none => simp only [Option.map_none,↓reduceIte,Option.map_some,blend_eq,play_eq]
    | some v =>
      have a : pack (payout j v) = pay (pack M) P j (Learn.play (pack x)) := by
        funext i
        rw [pay,← e,h]
        exact payout_eq j v i
      simp only [Option.map_some,reduceCtorEq,↓reduceIte]
      rw [ih,step_eq _ _ _ (play_eq _),a]
      rfl

def chooseQ := if P = 0 then (uniform n,1) else
  let v := train l M P j (Cost.innerBudget n j) 0
  (v.1.getD (uniform n),v.2+1)

theorem choose_eq (hl : Compatible l) :
    pack (chooseQ l M P j).1 = Quad.choose (pack M) P j := by
  rw [← Cost.innerEq,chooseQ]
  simp only [Rat.cast_eq_zero]
  split
  · exact uniform_eq _
  · have e := train_eq l M P j hl (Cost.innerBudget n j) 0
    have z : pack (0 : DistQ n) = 0 := by funext i; simp [pack]
    rw [z] at e
    unfold Cost.innerScan Quad.rounds Quad.bound
    rw [Fintype.card_fin]
    dsimp only
    rw [show n * (4*n*j+1)^2+1 = Cost.innerBudget n j from rfl,← e]
    cases (train l M P j (Cost.innerBudget n j) 0).1
    · exact uniform_eq _
    · rfl

end GraphRegularity.Machine
