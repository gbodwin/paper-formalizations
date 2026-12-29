import TrialCompact
import TrialCalibrate
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
variable {ε : ℚ}
def queue : Box Base (ℕ × Task) :=
  double.route (fun (n,h,a) => (n,(h,a))) (fun (n,t) (h,a) => (t,1,n,h,a))
def fast (o : Weak.Port α) := expand ▷▷ calibrate ▷▷ queue ▷▷ (lengthPass o).search
def fastLocal (n k κ : ℕ) :=
  let d := toleranceBits n k κ
  let w := wd n d κ
  Box.join (Compact.charge n 5 w) (Box.join (calibrateCost n w)
    (Box.join (addCost n) (Box.searchCost n (lengthTime n d κ 0))))
def fastCalls (n : ℕ) := n * Algorithmic.trials n * (n^2+2)
theorem queueT (w j : ℕ) (τ : ℚ) (A : MatrixQ n) :
    queue.Runs (addCost n) (base w j τ A) (n,task w j 1 τ A) := by
  unfold queue
  apply Box.wiring _ _ _ (header w n j τ,mcode w A) (doubleT n) <;> rfl
theorem fastT [NeZero n] (ho : port o q (toleranceBits n k κ) κ U)
    (ha : WL.Sized k A) (he : Bits k (ε:ℝ)) :
    let w := wd n (toleranceBits n k κ) κ
    let j := 8*κ
    (fast o).Runs (fastLocal n k κ + fastCalls n * U) (input w j ε A)
      (endSeek w j (n+1) (threshold A ε κ) A (Machine.start A ε q (order n) κ U).1) := by
  intro w j
  let d := toleranceBits n k κ
  have a := ha.mono (scaleBound n k κ)
  have e := he.mono (scaleBound n k κ)
  have g := expandT a e κ
  have h := calibrateT (a.mono (roomK n d κ)) (e.mono (roomK n d κ)) (hasRoom n d κ) (roomJ n d κ)
  have t := queueT w j (threshold A ε κ) A
  have l := seekT ho a (tauBound ha he κ) n (r:=1) (Nat.add_le_add_right (Nat.le_self_pow (by decide) _) _)
  have b := g.seqT (h.seqT (t.seqT l))
  apply b.mono
  rw [lengthBill]
  dsimp only [fastLocal,fastCalls,d,w,wd,Box.join,Box.searchCost]
  exact le_of_eq (by ring)
end GraphRegularity.Gate.Trial
