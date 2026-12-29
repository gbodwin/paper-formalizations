import AdaptiveLoop
import AdaptiveBounds
namespace GraphRegularity.Gate.Blocks.Loop
open Addr Machine Occ.Word
open Occ.Stack (encodePart)
variable {α : Type} {o : Weak.Port α} {n b U : ℕ} [NeZero n]
  {A : MatrixQ n} {q : OracleQ n} {δ : ℚ}

def handTime (n b j U : ℕ) :=
  let w := Weak.width n b
  Copy.time (Weak.memSize n w)+1+(Strong.duration n j b U+1)+(Drain.time n w j+1)+1
theorem handoff (ho : Weak.Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ))
    (k : ℕ) (f : Bool) (P : Occ.Part (Fin n)) (best : Rows) (old : Store) :
    let w := Weak.width n b
    let m := memory w (weighted A δ)
    let p := encodePart P
    let c := RR.config q U true A δ
    Within (step o) (handTime n b P.k U) (.ready (k+1) f n m p best old)
      (.refine k f n m (Change.start p best (Occ.Stack.extra c P) old
        (record w (Occ.tick c P).score))) := by
  intro w m p c
  have x := (Copy.clone m).lift (g := step o) (.copy k f n p best old)
    (by intro i j e; simp only [step,e])
  rw [show m.length = Weak.memSize n w from Weak.memLen _ _] at x
  have y := (Within.fromRun (Strong.run o ho h hp P)).lift (g := step o)
    (.packet k f m best old) (by intro i j e; simp only [step,e])
  have z := (Drain.exactTime P (matrixData (weighted A δ) P) w
    (Packet.vec P q (Packet.R P A δ))).lift (g := step o)
    (.wipe k f n m p best (Occ.Stack.extra c P) old (record w (Occ.tick c P).score))
    (by intro i j e; simp only [step,e])
  have a : Within (step o) (Copy.time (Weak.memSize n w)+1) (.ready (k+1) f n m p best old)
      (.copy k f n p best old (.done m m)) := .cons rfl (.exactT x)
  exact ((a.trans (.cons rfl y)).trans (.cons rfl (.exactT z))).trans (.one rfl)
end GraphRegularity.Gate.Blocks.Loop
