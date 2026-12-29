import CompactChoice
namespace GraphRegularity.Gate.Compact
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
def prices (d : Fin n → ℕ) := 0::1::Addr.row (costsQ d)
def selectorCost (n b s D : ℕ) := charge n (n+2) (Select.precision n b D)+Select.totalTime n b s D
theorem selector (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Pack.Responds F L (Select.precision n b (W d)) s)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) (hl : LP.Exact (asLP L)) (hw : 0 < W d) :
    let w := Select.precision n b (W d)
    ∃ D : Pair n,
      (Trace.advance (next Select.beginWith (Select.move F)))^[selectorCost n b s (W d)]
        (pair Select.Input n w (pack (prices d)) (pack (matrix A))) =
        .run (.run (.done n ((W d)^2*n^2) (Pack.mem A d w)
          (some (Level.encode D,record w (Rank.score A d D))))) ∧
      0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (PositiveSelector.matrix A) (costs d) C| ≤
          |Layers.ratio (PositiveSelector.matrix A) (costs d) D| := by
  intro w
  let K := Expr.width (Rank.ops n) (b+W d)
  have l : b+W d ≤ K := Nat.le_add_left _ _
  have g : ∀ x ∈ prices d, Fits w (rep x) := by
    apply fit01 (w:=K)
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have v : d i ≤ W d := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact fits_bits (WL.natBit (v.trans ((Nat.le_add_left _ _).trans l)))
  have u := prepare Select.beginWith (Select.move F) (prices d) A g
    (matrix_fit A (b:=b) h ((Nat.le_add_right _ _).trans l))
  rw [show (prices d).length=n+2 by simp [prices,Addr.row]] at u
  obtain ⟨D,v,x,y,z⟩ := Select.optimum h hn hf hs hl hw
  have p := (Within.fromRun v).lift (g:=next Select.beginWith (Select.move F))
    PairState.run (by intro i t e;simp only [next,e,Option.map_some])
  exact ⟨D,(u.trans p).run rfl,x,y,z⟩
end GraphRegularity.Gate.Compact
