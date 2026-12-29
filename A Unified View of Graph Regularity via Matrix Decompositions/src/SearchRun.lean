import OuterRun
namespace GraphRegularity.Machine
open Algorithmic Quad
variable {n : ℕ} (A : MatrixQ n) (τ : ℚ) (q : OracleQ n) (l : Axes n) (κ U : ℕ)

/-- U covers the external call. Per reading charge formation of e, an n²
residual calculation, rectangle sum, threshold logic and masked update.
The last term covers score normalization. -/
def readCost (n U : ℕ) := U+8*n*n+3*n+12
def trialCharge (n r U : ℕ) := (r+1)*readCost n U+2*n+1
def failCharge (n U : ℕ) := U+3*n*n+12*n+10

def outer (r : ℕ) : ℕ → DistQ n → Timed (Option (Record n))
  | 0,_ => (none,0)
  | k+1,x =>
    let z := view (playArray x)
    let D := prefixQ A τ q z r
    if accepted A τ q z D.F then
      (some ⟨r,weightsQ z,D⟩,trialCharge n r U)
    else
      let a := failed A q l κ z D.F
      let v := outer r k (view (stepArray x z a.1))
      (v.1,trialCharge n r U + failCharge n U + a.2 + v.2)

def seek : ℕ → ℕ → Timed (Option (Record n))
  | 0,_ => (none,0)
  | k+1,r =>
    let u := outer A τ q l κ U r (trials n) 0
    match u.1 with
    | some D => (some D,u.2)
    | none =>
      let v := seek k (r+1)
      (v.1,u.2+v.2)

variable {q l} {Q : OracleR n} [NeZero n]

open scoped Classical in
theorem outer_eq (hq : Match q Q) (hl : Compatible l) (r k : ℕ) (x : DistQ n)
    (hx : ∀ i, 0 ≤ pack x i) :
    (outer A τ q l κ U r k x).1.map output =
    (Cost.visit (Cost.advance (reward (pack A) τ Q (certificate Q κ) r))
      (fun s => if passed (pack A) τ Q r (Learn.play s) then some
        (trial (pack A) τ Q (Learn.play s) r) else none) k (pack x)).1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h : Learn.Prob (pack (playQ x)) := (play_eq x).symm ▸ Learn.play_prob hx
    obtain ⟨a,g⟩ := trial_record A τ hq (playQ x) h r
    rw [play_eq] at a g
    rw [outer,Cost.visit]
    simp only [playView,stepView]
    split
    · rename_i he
      rw [ite_eq_left (g.mp he)]
      exact congrArg some a
    · rename_i he
      rw [ite_eq_right (mt g.mpr he)]
      dsimp only
      rw [ih,step_eq _ _ _ (play_eq x),failed_eq A τ κ hq hl _ h,play_eq]
      · rfl
      · rw [step_eq _ _ _ (play_eq x)]
        exact fun i => le_max_left _ _

theorem length_eq (hq : Match q Q) (hl : Compatible l) (r : ℕ) :
    (outer A τ q l κ U r (trials n) 0).1.map output =
    (Cost.outerScan (pack A) τ Q κ r).1 := by
  rw [outer_eq A τ κ U hq hl _ _ _ (by simp [pack]),Cost.outerScan,Fintype.card_fin]
  rw [show pack (0 : DistQ n) = 0 by funext i; simp [pack]]

theorem seek_eq (hq : Match q Q) (hl : Compatible l) (k r : ℕ) (hr : 0 < r) :
    (seek A τ q l κ U k r).1.map output =
    (Cost.visit Nat.succ (Cost.attempt (pack A) τ Q κ) k r).1 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [seek,Cost.visit,Cost.attempt,ite_eq_right hr.ne',← length_eq A τ κ U hq hl]
    dsimp only
    cases (outer A τ q l κ U r (trials n) 0).1
    · exact ih _ (Nat.succ_pos _)
    · rfl

theorem first_eq (hq : Match q Q) (hl : Compatible l) (k : ℕ) :
    (seek A τ q l κ U k 1).1.map output = (Cost.scan (pack A) τ Q κ k).1 := by
  rw [Cost.scan,Cost.visit]
  exact seek_eq _ _ _ _ hq hl k 1 (by decide)

theorem fast_fit (hq : Match q Q) (hl : Compatible l) :
    TableRun.Fits (Fast.initial (pack A) τ Q κ) ((seek A τ q l κ U n 1).1.map data) := by
  rw [← Cost.fastEq,Fintype.card_fin,← first_eq A τ κ U hq hl]
  exact fit _

end GraphRegularity.Machine
