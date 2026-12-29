import RuleTable
import RulePool
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open GraphRegularity.Dynamic Algorithmic Algorithmic.Fast Algorithmic.Arithmetic Calibrated TableRun
variable {V : Type} [Fintype V] (rule : Rule V)
variable [DecidableEq V] [Nonempty V]
variable {B : V × V → ℚ} {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p)
variable (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
variable {ε C : ℝ} {Q : Mat V → Cut V} {κ s a : ℕ} {Z : Option (Data V)}
include ha hn hu
theorem loop_count {c q d : ℕ} (he : 0 < ε)
    (fit : Loops.useDP A → Fits (initial rule A (tol κ (ε/2) (m A)) Q κ) Z)
    (cap : if Loops.useDP A then Fast.Cap (initial rule A (tol κ (ε/2) (m A)) Q κ) c q
      else (Loops.pool A).card ≤ d*(Fintype.card V+1))
    (ok : ℕ → Bool) (b : Bool) :
    (loops v xs B Z ok b).2 ≤ loopLimit (Fintype.card V) c q d := by
  unfold loops loopLimit
  dsimp only
  apply Nat.add_le_add guard_le
  split
  next yes =>
    have p := (guard_ok ha).mp yes
    have hm := p.1
    rw [ite_eq_left p] at cap
    exact (execute_bound rule v xs hn hu (by unfold tol; positivity) (fit p) cap ok b).trans
      (Nat.le_add_right _ _)
  next no =>
    rw [ite_eq_right (mt (guard_ok ha).mpr no)] at cap
    have len := (DPTime.generated_le A).trans (Nat.mul_le_mul_right _ cap)
    rw [mul_assoc,← sq,← padLength xs hn hu ha] at len
    have g : 2*oneScore (Fintype.card V) b+1 ≤ each (Fintype.card V) := by
      unfold each oneScore; split <;> omega
    have sz := List.toFinset_card_of_nodup hn
    rw [hu,card_univ] at sz
    apply le_trans _ (Nat.le_add_left _ _)
    unfold padQuery
    dsimp only
    rw [← sz]
    exact Nat.add_le_add_right ((scan_cost B ok b _).trans (Nat.mul_le_mul len g)) _

theorem loop_additive (bin : Loops.Binary A) (hq : Oracle.Guarantee Q κ)
    (he : 0 < ε) (fit : Loops.useDP A → Fits (initial rule A (tol κ (ε/2) (m A)) Q κ) Z)
    (ok : ℕ → Bool) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := (loops v xs B Z ok b).1
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*m (Loops.off A)/2 := by
  unfold loops
  dsimp only
  split
  next yes =>
    have p := (guard_ok ha).mp yes
    have hm := p.1
    have h := execute_correct rule v xs hn hu ha (by unfold tol; positivity) hq (fit p) ok b S hs
    have e : m A ≤ 2*m (Loops.off A) := by
      have l := p.2
      unfold m at *
      linarith only [l,Loops.total_split A]
    refine ⟨h.1,h.2.trans (add_le_add_right ?_ _)⟩
    unfold tol
    field_simp
    linarith
  next no =>
    have h := padExact xs hn hu ha bin ok b S hs
    have e : 0 ≤ m (Loops.off A) := div_nonneg (sum_nonneg fun i _ => bin.offnn i) (by norm_num)
    exact ⟨h.1,h.2.trans (le_add_of_nonneg_right (by positivity))⟩

end GraphRegularity.Rule
