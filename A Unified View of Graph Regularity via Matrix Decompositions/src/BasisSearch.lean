import BasisPlay
noncomputable section
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Quad
variable {n : ℕ} (A : MatrixQ n) (τ : ℚ) (κ U : ℕ) {q : OracleQ n} {l : Axes n} {Q : OracleR n} [NeZero n]
theorem failed_basis (hq : Match q Q) (hl : Complete l) (z : DistQ n) (hz : Learn.Prob (pack z))
    (r : ℕ) :
    pack (failed A q l κ z (prefixQ A τ q z r).F).1 =
      reward (pack A) τ Q ((basisRule hl).certificate Q κ) r (pack z) := by
  let M := hadQ A (prefixQ A τ q z r).F
  have e : pack M = had (pack A) (trial (pack A) τ Q (pack z) r).F := by
    rw [had_eq,(prefix_eq A τ z hq hz r).1]
  have a : pack (chooseQ l M |read M (q M)| (8*κ)).1 = (basisRule hl).certificate Q κ (pack M) := by
    rw [choose_basis _ _ _ _ hl,Rat.cast_abs,rect_read,hq]
    rfl
  funext i
  rw [reward,← e,← a,← weights_eq]
  simp only [failed,store_eq,view_eq,loss,pack,M,Rat.cast_natCast]
  rw [← DPTime.floor_transfer,Rat.cast_div]
open scoped Classical in
theorem outer_basis (hq : Match q Q) (hl : Complete l) (r k : ℕ) (x : DistQ n)
    (hx : ∀ i, 0 ≤ pack x i) :
    (outer A τ q l κ U r k x).1.map output =
    (Cost.visit (Cost.advance (reward (pack A) τ Q ((basisRule hl).certificate Q κ) r))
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
      rw [ih,step_eq _ _ _ (play_eq x),failed_basis A τ κ hq hl _ h,play_eq]
      · rfl
      · rw [step_eq _ _ _ (play_eq x)]
        exact fun i => le_max_left _ _

theorem length_basis (hq : Match q Q) (hl : Complete l) (r : ℕ) :
    (outer A τ q l κ U r (trials n) 0).1.map output =
    ((basisRule hl).outerScan (pack A) τ Q κ r).1 := by
  rw [outer_basis A τ κ U hq hl _ _ _ (by simp [pack]),Rule.outerScan,Fintype.card_fin]
  rw [show pack (0 : DistQ n) = 0 by funext i; simp [pack]]

theorem seek_basis (hq : Match q Q) (hl : Complete l) (k r : ℕ) (hr : 0 < r) :
    (seek A τ q l κ U k r).1.map output =
    (Cost.visit Nat.succ ((basisRule hl).attempt (pack A) τ Q κ) k r).1 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [seek,Cost.visit,Rule.attempt,ite_eq_right hr.ne',← length_basis A τ κ U hq hl]
    dsimp only
    cases (outer A τ q l κ U r (trials n) 0).1
    · exact ih _ (Nat.succ_pos _)
    · rfl

theorem first_basis (hq : Match q Q) (hl : Complete l) (k : ℕ) :
    (seek A τ q l κ U k 1).1.map output = ((basisRule hl).scan (pack A) τ Q κ k).1 := by
  rw [Rule.scan,Cost.visit]
  exact seek_basis _ _ _ _ hq hl k 1 (by decide)

theorem fast_fit_basis (hq : Match q Q) (hl : Complete l) :
    TableRun.Fits ((basisRule hl).initial (pack A) τ Q κ) ((seek A τ q l κ U n 1).1.map data) := by
  rw [← Rule.fastEq,Fintype.card_fin,← first_basis A τ κ U hq hl]
  exact fit _

end GraphRegularity.Machine
