import PivotMeter
import SelectorRunNotes
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Machine GraphRegularity.Cost
open NotesBridge
namespace SelectorRun.WS
variable {n b k : ℕ} {A : QMat n}

def charge (b k : ℕ) := k*scalarTime (Expr.width k b+1)

def perform (e : Expr) (h : Expr.Small b e) (hk : e.ops ≤ k) : Run ℚ := by
  have a := Expr.run_ok h (w := Expr.width k b) (by unfold Expr.width; gcongr)
  let t := Expr.run (Expr.width k b+1) e
  exact (asRat t.1 a.1,t.2)

theorem performed (e : Expr) (h : Expr.Small b e) (hk : e.ops ≤ k) :
    (perform e h hk).1 = e.value ∧ (perform e h hk).2 ≤ charge b k := by
  have a := Expr.run_ok h (w := Expr.width k b) (by unfold Expr.width; gcongr)
  exact ⟨asRat_ok a.1,a.2.trans (Nat.mul_le_mul_right _ hk)⟩

def numE (A : QMat n) (C : Pair n) :=
  Machine.collect fun i => Machine.collect fun j => .lit (atom A C i j)

def adds (n : ℕ) := n*(n+1)
theorem valid (ha : LP.Input A b) (C : Pair n) :
    Expr.Small b (numE A C) ∧ (numE A C).ops ≤ adds n := by
  apply collectBudget (k := n)
  intro i
  have h : ∀ j, Expr.Small b (.lit (atom A C i j)) ∧ (Expr.lit (atom A C i j)).ops ≤ 0 := by
    intro j
    refine ⟨?_,le_rfl⟩
    change Bits b (atom A C i j:ℝ)
    unfold atom; split
    · exact ha _
    · simpa using (Bits.zero (b := b))
  simpa using collectBudget _ h

def numerator (ha : LP.Input A b) (C : Pair n) :=
  perform _ (valid ha C).1 (valid ha C).2

theorem numerator_spec (ha : LP.Input A b) (C : Pair n) :
    (numerator ha C).1 = Search.num A C ∧ (numerator ha C).2 ≤ charge b (adds n) := by
  obtain ⟨e,g⟩ := performed _ (valid ha C).1 (valid ha C).2
  refine ⟨e.trans ?_,g⟩
  rw [numE,Search.num,Fintype.sum_prod_type,collected]
  simp only [collected,Expr.value]
  rfl

def mag (x : ℚ) := if x.num < 0 then -x else x
theorem mag_eq (x : ℚ) : mag x = |x| := by
  unfold mag
  simp only [Rat.num_neg]
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

def keyE (x : ℚ) (l r : ℕ) :=
  Expr.binary .div (.binary .mul (.lit x) (.lit (mag x))) (.binary .mul (.lit l) (.lit r))

def bits (n b w : ℕ) := n^2*(b+1)+w

theorem key_fit (ha : LP.Input A b) (C : Pair n) (d : Fin n → ℕ) :
    Expr.Small (bits n b (W d)) (keyE (numerator ha C).1
      (sideRun d C.1).1 (sideRun d C.2).1) := by
  rw [(numerator_spec ha C).1,side_eq,side_eq]
  have h := (LP.numerator ha C).mono (Nat.le_add_right _ (W d))
  refine ⟨⟨h,?_⟩,?_,?_⟩
  · change Bits _ (mag (Search.num A C):ℝ)
    rw [mag_eq,Rat.cast_abs]; exact h.abs
  · change Bits _ ((volN d C.1:ℚ):ℝ)
    rw [Rat.cast_natCast]; exact (Bits.nat (vol_bound _ _)).mono (Nat.le_add_left _ _)
  · change Bits _ ((volN d C.2:ℚ):ℝ)
    rw [Rat.cast_natCast]; exact (Bits.nat (vol_bound _ _)).mono (Nat.le_add_left _ _)

def scoreW (ha : LP.Input A b) (d : Fin n → ℕ) (C : Pair n) : Run (Bool × ℚ) :=
  let x := numerator ha C
  let l := sideRun d C.1
  let r := sideRun d C.2
  let y := perform (keyE x.1 l.1 r.1) (key_fit ha C d) (k := 3) le_rfl
  ((decide (0 < l.1 ∧ 0 < r.1),y.1),x.2+l.2+r.2+y.2+(n+4))

def scoreTime (n b w : ℕ) :=
  charge b (adds n)+totalCost n 6+totalCost n 6+charge (bits n b w) 3+(n+4)

theorem score_spec (ha : LP.Input A b) (d : Fin n → ℕ) (C : Pair n) :
    (scoreW ha d C).1 = (decide (0 < Search.den (costsQ d) C),
      Search.key (Search.num A) (costsQ d) C) ∧
    (scoreW ha d C).2 ≤ scoreTime n b (W d) := by
  obtain ⟨e,t⟩ := performed _ (key_fit ha C d) (k := 3) le_rfl
  have m := (numerator_spec ha C).2
  unfold scoreW
  dsimp only
  constructor
  · rw [e,(numerator_spec ha C).1,side_eq,side_eq]
    simp only [PositiveSelector.valid]
    simp only [keyE,Expr.value,eval,mag_eq,Search.key,den_eq]
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add m (by rw [side_eq])) (by rw [side_eq])) t) _

end SelectorRun.WS
