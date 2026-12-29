import AdaptiveStep
namespace GraphRegularity.Gate.Blocks.Loop
open Machine Addr
open Addr.Weak (Port Interface roomInput)
variable {α : Type} {o : Port α} {n b U : ℕ} [NeZero n] {A : MatrixQ n} {q : OracleQ n} {δ : ℚ}
def totalTime (n b U k : ℕ) :=
  weightBill n (Occ.Word.nextWidth n b) + (k*roundTime n b U + 1 + 1)
theorem tariff (n b U k : ℕ) :
    totalTime n b U k = totalTime n b 0 k + k*(n*n*U) := by
  unfold totalTime roundTime handTime
  dsimp only
  rw [Strong.tariff n n b U]
  ring

def start (α : Type) (n k : ℕ) (m : Store) (a b : Grid) (d : Store) : State α :=
  .setup k a b d (beginAt weights 0 n m [])
theorem machine (ho : Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ)) (k : ℕ) :
    let w := Weak.width n b
    let a := Occ.Stack.encodePart (Occ.first (Fin n))
    let l := (Occ.Word.repeatWord q U true h hp k).out
    (Trace.advance (step o))^[totalTime n b 0 k + k*(n*n*U)]
      (start α n k (memory w (seed A δ)) a a (record w 0)) =
      .done n (memory w (weighted A δ)) (Occ.Stack.encodePart l.current)
        (Occ.Stack.encodePart l.best) (record w l.score) := by
  intro w a l
  have u := (prepare h hp (roomInput n b)).lift (g := step o) (.setup k a a (record w 0))
    (by intro x y t; simp only [step,t])
  have v := rounds ho h hp k 0
  dsimp only at v
  rw [zero_add] at v
  rw [← tariff]
  unfold l
  rw [WL.Bill.exactOut]
  exact (u.trans (.cons rfl (v.trans (.one rfl)))).run rfl
end GraphRegularity.Gate.Blocks.Loop
