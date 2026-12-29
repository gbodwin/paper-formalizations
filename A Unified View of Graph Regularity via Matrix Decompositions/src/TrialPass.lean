import TrialBegin
import TrialRetry
import TrialUntil
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def onePass (o : Weak.Port α) : Box Live (Won ⊕ Live) :=
  beginPass o ▷▷ succeed.branch (retryR o)
def passCost (n k κ U : ℕ) :=
  let b := WL.slate n k
  let w := width n b (8*κ)
  Box.join (beginCost n w U (n^2))
    (succeedCost n w+retryRCost n b (8*κ) (n^2) U)
def bits (n k κ : ℕ) := level n (WL.slate n k) (8*κ)
def wd (n k κ : ℕ) := precision n (bits n k κ)
def port (o : Weak.Port α) (q : OracleQ n) (k κ U : ℕ) :=
  Weak.Contract o q (wd n k κ) (bits n k κ) U
theorem passT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (hx : WL.Scores s x) (hs : s ≤ Algorithmic.trials n*n) (hr : r ≤ n^2) :
    let j := 8*κ
    let w := wd n k κ
    let z := playQ x
    let D := prefixQ A τ q z r
    (onePass o).Runs (passCost n k κ U) (live w j r τ A x)
      (if accepted A τ q z D.F then Sum.inl (win w j τ A ⟨r,weightsQ z,D⟩)
       else Sum.inr (live w j r τ A (next A q κ x D.F))) := by
  intro j w z D
  let b := WL.slate n k
  have c := WL.slate_room n k
  have l := large n b j
  have h0 : WL.playBits n s ≤ b := WL.slate_ok hs
  have h1 : s ≤ b := le_trans (by unfold WL.playBits;omega) h0
  have m := ha.mono ((Nat.le_add_right k 4).trans c.hk)
  have hz := (WL.play_bits (hx.bits le_rfl)).mono h0
  have hf := (WL.prefix_size ht A q z r).mono (c.fit hr)
  have g := beginT (j:=j) ho c m ht hx h1 hz hr
  dsimp only at g
  have y := succeedT (c.hn.trans l) (hz.mono l) j τ A x D
  have v := retryRT (D:=D) (κ:=κ) ho c.hn m hx h1 hz hf τ
  have h : beginCost n w U r ≤ beginCost n w U (n^2) := by
    dsimp only [beginCost,Box.join,rowsCost,Box.repeatTime];gcongr
  have t : retryRCost n b j r U ≤ retryRCost n b j (n^2) U := by
    dsimp only [retryRCost,Box.join];gcongr
  unfold onePass
  cases e : accepted A τ q z D.F with
  | true =>
    simp only [ite_true]
    rw [show accepted A τ q (playQ x) (prefixQ A τ q (playQ x) r).F = true from e] at g
    exact (g.mono h).seqT ((y.yes (retryR o)).mono (Nat.le_add_right _ _))
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [show accepted A τ q (playQ x) (prefixQ A τ q (playQ x) r).F = false from e] at g
    exact (g.mono h).seqT ((v.no succeed).mono (t.trans (Nat.le_add_left _ _)))
end GraphRegularity.Gate.Trial
