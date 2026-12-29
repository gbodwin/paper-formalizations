import TableRunPad
open Finset
namespace GraphRegularity.TableRun
open GraphRegularity.Dynamic Algorithmic Algorithmic.Fast Algorithmic.Arithmetic Calibrated
variable {V : Type} [Fintype V] [DecidableEq V]

def guardDP (B : V × V → ℚ) : Bool × ℕ :=
  let z := (∑ p, B p)/2
  let n := Fintype.card V
  if 0 < z then (decide ((∑ i, B (i,i)) ≤ z),n*n+2+n+1)
  else (false,n*n+2)

def loops (v : V) (xs : List V) (B : V × V → ℚ) (Z : Option (Data V))
    (ok : ℕ → Bool) (b : Bool) :=
  let f := guardDP B
  let p := if f.1 then execute v xs B ok b Z else padQuery B xs ok b
  (p.1,f.2+p.2)

variable {B : V × V → ℚ} {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p)
variable (v : V) (xs : List V) (hn : xs.Nodup) (hu : xs.toFinset = univ)
variable {ε C : ℝ} {Q : Mat V → Cut V} {κ s a : ℕ} {Z : Option (Data V)}
include ha
omit [DecidableEq V] in
theorem guard_ok : (guardDP B).1 ↔ Loops.useDP A := by
  have hm : 0 < (∑ p, B p)/2 ↔ 0 < m A := by
    unfold m total
    simp only [← ha,← Rat.cast_sum]
    exact_mod_cast Iff.rfl
  have hl : (∑ i, B (i,i)) ≤ (∑ p, B p)/2 ↔ Loops.loops A ≤ m A := by
    unfold Loops.loops m total
    simp only [← ha,← Rat.cast_sum]
    exact_mod_cast Iff.rfl
  unfold guardDP Loops.useDP
  dsimp only
  split <;> simp_all

omit ha [DecidableEq V] in
theorem guard_le : (guardDP B).2 ≤ Fintype.card V*Fintype.card V+2+Fintype.card V+1 := by
  unfold guardDP
  dsimp only
  split <;> dsimp only <;> omega

def loopLimit (n c q d : ℕ) := n*n+2+n+1 + (DPTime.bound n c q 0 0 (each n) +
  (d*(n+1)^2 * each n + 2*n*(n+1)))

include hn hu
variable [Nonempty V]

open scoped Classical
theorem loop_count {c q d : ℕ} (he : 0 < ε)
    (fit : Loops.useDP A → Fits (initial A (tol κ (ε/2) (m A)) Q κ) Z)
    (cap : if Loops.useDP A then Fast.Cap (initial A (tol κ (ε/2) (m A)) Q κ) c q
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
    exact (execute_bound v xs hn hu (by unfold tol; positivity) (fit p) cap ok b).trans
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
    (he : 0 < ε) (fit : Loops.useDP A → Fits (initial A (tol κ (ε/2) (m A)) Q κ) Z)
    (ok : ℕ → Bool) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let T := (loops v xs B Z ok b).1
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + ε*m (Loops.off A)/2 := by
  unfold loops
  dsimp only
  split
  next yes =>
    have p := (guard_ok ha).mp yes
    have hm := p.1
    have h := execute_correct v xs hn hu ha (by unfold tol; positivity) hq (fit p) ok b S hs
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

end GraphRegularity.TableRun
