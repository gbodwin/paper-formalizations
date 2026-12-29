import AddrRequest
namespace GraphRegularity.Gate.Addr.Weak
open Machine Occ.Word
variable {α : Type} {o : Port α} {n b U : ℕ} {A : MatrixQ n} {q : OracleQ n} {δ : ℚ}

def width (n b : ℕ) := resWidth n (nextWidth n b)
def askTime (n b U : ℕ) :=
  seekTime n (nextWidth n b)+portTime n (width n b) U+scoreTime n (nextWidth n b)
def Interface (o : Port α) (q : OracleQ n) (b U : ℕ) :=
  Contract o q (width n b) (blockWidth n b) U

theorem room (n b : ℕ) : blockWidth n b ≤ nextWidth n b := by
  unfold nextWidth RR.scoreWidth WL.readWidth Expr.width
  omega
theorem roomNode (n b : ℕ) : nodeWidth n b ≤ nextWidth n b :=
  le_trans (Nat.le_add_left _ _) (room n b)
theorem roomInput (n b : ℕ) : b ≤ nextWidth n b :=
  le_trans (inputWidth b n) (roomNode n b)
theorem roomScore (n b : ℕ) : nextWidth n b ≤ Expr.width (residualOps n) (nextWidth n b) :=
  Nat.le_add_left _ _

theorem matrix_eq (A : MatrixQ n) (δ : ℚ) (P : Occ.Part (Fin n)) :
    values (weighted A δ) P = (RefineRun.residual (Equiv.refl _) A δ P.f).1 := by
  funext p
  exact (RefineRun.tab_eq _ _ p).symm

theorem ask [NeZero n] (ho : Interface o q b U) (h : WL.Sized b A) (hp : Cost.Bits b (δ:ℝ))
    (P : Occ.Part (Fin n)) :
    let c := RR.config q U false A δ
    let w := width n b
    Within (move o) (askTime n b U)
      (.work (initial n (memory w (weighted A δ)) (Occ.Stack.encodePart P)))
      (.out (fresh n) (Occ.Stack.extra c P) (record w (Occ.tick c P).score)) := by
  intro c w
  let d := weighted A δ
  have hr : WL.Sized (blockWidth n b) (values d P) := by
    rw [show d = weighted A δ from rfl,matrix_eq]
    exact blockBits P h hp
  have a := requestT o (d := d) (h.mono (roomInput n b)) ((nodeBits h hp).mono (roomNode n b)) P
  have u := exchange o ho P hr
  have z := scoreT o (matrixData d P) (hr.mono (room n b)) (q (values d P))
  have t := (a.trans u).trans z
  change Within _ _ _ (Q.out _ (reply (q (values d P)))
    (record w (RefineRun.readCut (values d P) (q (values d P))).1)) at t
  rw [show d = weighted A δ from rfl,matrix_eq] at t
  exact t
end GraphRegularity.Gate.Addr.Weak
