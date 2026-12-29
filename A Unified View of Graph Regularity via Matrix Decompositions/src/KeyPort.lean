import KeyCell
import AddrWeak
namespace GraphRegularity.Gate.Blocks
open Addr Machine Addr.Weak
variable {α : Type} {o : Port α} {n b j U : ℕ} {q : OracleQ n}
def loan (n w U : ℕ) := U+(1+(replaceTime w (2+5*n) (n*n)+1)+1)
theorem receive {w : ℕ} (ho : Contract o q w j U) (d : Data n) (M : MatrixQ n)
    (hr : WL.Sized j M) :
    Within (Weak.move o) (loan n w U) (.call (slot n) (memory w d) [] (o.send (mcode w M)))
      (.update (.done (fresh n) (reply (q M)) (memory w {d with M := M}))) := by
  let cuts := reply (q M)
  obtain ⟨t,ht,st,rt⟩ := ho M hr
  have a := ht.lift (g := Weak.move o) (.call (slot n) (memory w d) [])
    (by intro i k h; simp only [Weak.move,h])
  have c := clearGrid o (slot n) (memory w d) [] (mcode w M) cuts
  have z : put (slot n) .ptr 0 = fresh n := by
    simp [slot,put,show Function.update (fresh n) Reg.ptr 0 = fresh n from Function.update_eq_self _ _]
  have f : slot n .ptr = 2+5*n := by simp [slot,put]
  rw [z,f] at c
  have p := (Addr.replaceT w (headY d) (mcode w d.M) (mcode w M) []
    (by rw [lengthM,lengthM]) (n*n) (lengthM _ _)).lift (g := Addr.tick) (.install (fresh n) cuts)
    (by intro i k h; simp only [Addr.tick,h])
  rw [lengthY,← formatY w d] at p
  have k := (p.trans (.cons rfl (.refl _))).lift (g := Weak.move o) Q.update
    (by intro i l h; simp only [Weak.move,h])
  rw [show memory w {d with M := M} = table w (headY d) ++ (mcode w M ++ []) from
    formatY w {d with M := M}]
  exact a.trans (.cons (by simp only [Weak.move,st,rt,cuts]) (.exactT (c.trans k)))

def serve (n b U : ℕ) := loan n (resWidth n b) U + scoreTime n b
theorem answer (ho : Contract o q (resWidth n b) j U) (hj : j ≤ b) (d : Data n) (M : MatrixQ n)
    (hr : WL.Sized j M) :
    let w := resWidth n b
    Within (Weak.move o) (serve n b U) (.call (slot n) (memory w d) [] (o.send (mcode w M)))
      (.out (fresh n) (reply (q M)) (record w (RefineRun.readCut M (q M)).1)) :=
  (receive ho d M hr).trans (scoreT o {d with M := M} (hr.mono hj) (q M))
end GraphRegularity.Gate.Blocks
