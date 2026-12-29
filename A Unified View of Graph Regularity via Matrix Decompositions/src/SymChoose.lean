import SymEmit
import SymSetup
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
def empty (n : ℕ) : Machine.Record n := ⟨0,fun _ => 1,⟨0,Fin.elim0,Fin.elim0⟩⟩
theorem zeroRoom (n k : ℕ) : Room k (empty n) :=
  ⟨Nat.zero_le _,fun _ => WL.oneBit,fun i => Fin.elim0 i⟩
def idle : Box Base Won :=
  ones.route (fun (n,h,m) => ((n,h,[],[]),m)) (fun (n,h,_,y) m => (0,n,h,m,y,[],[]))
theorem idleT (n b j : ℕ) (τ : ℚ) (A : MatrixQ n) :
    let w := precision n b
    idle.Runs (onesCost n w) (base w j τ A) (win w j τ A (empty n)) := by
  intro w
  unfold idle
  apply Box.wiring _ _ _ (mcode w A) (onesT n b j τ) <;> rfl
def choose (o : Weak.Port α) : Box (Bool × Bool × Base) Won :=
  ((program o).branch idle).route (fun (u,v,t) => ((u && !v,t),()))
    (fun s _ => Sum.elim id id s)
def choiceTime (n k κ U : ℕ) := time n k κ U + onesCost n (wd n k κ)
def selected [NeZero n] (q : OracleQ n) (κ U : ℕ) (hA : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (ε : ℚ) := if 0 < τ ∧ ε ≤ 1 then (fullWord q κ U hA ht).1 else empty n
theorem selectedRoom [NeZero n] (q : OracleQ n) (κ U : ℕ) (hA : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (ε : ℚ) : Room k (selected q κ U hA ht ε) := by
  unfold selected
  split
  · exact fullSize q κ U hA ht
  · exact zeroRoom n k
theorem chooseT [NeZero n] (ho : port o q k κ U) (hA : WL.Sized k A) (ht : Bits k (τ:ℝ)) (ε : ℚ) :
    let w := wd n k κ
    let j := 8*κ
    (choose o).Runs (choiceTime n k κ U) (decide (ε ≤ 1),decide (τ ≤ 0),base w j τ A)
      (win w j τ A (selected q κ U hA ht ε)) := by
  intro w j
  unfold choose selected choiceTime
  split
  · rename_i g
    apply Box.wiring _ _ _ () (((programT ho hA ht).yes idle).mono (Nat.le_add_right _ _))
    · simp only [decide_eq_true g.2,decide_eq_false (not_le.mpr g.1)];rfl
    · rfl
  · rename_i g
    have t : (decide (ε ≤ 1) && !decide (τ ≤ 0)) = false := by
      by_cases u : ε ≤ 1
      · simp [u,le_of_not_gt (fun h => g ⟨h,u⟩)]
      · simp [u]
    apply Box.wiring _ _ _ () (((idleT n (bits n k κ) j τ A).no (program o)).mono
      (Nat.le_add_left _ _))
    · simp only [t];rfl
    · rfl
end GraphRegularity.Gate.Trial.Symmetric
