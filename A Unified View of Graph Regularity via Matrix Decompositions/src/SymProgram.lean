import SymChoose
import SymCosts
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
def run (o : Weak.Port α) := init ▷▷ test ▷▷ choose o ▷▷ emit
def ticks (n b κ U : ℕ) :=
  let k := wide n b
  let w := wd n k κ
  Box.join (initCost n b κ) (Box.join (testCost n w) (Box.join (choiceTime n k κ U) (emitCost n w)))
theorem runT [NeZero n] (ho : port o q (wide n b) κ U) (h : WL.Sized b A)
    (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let D := selected q κ U (h.mono (more n b)) (targetBits h ha hc he) ε
    (run o).Runs (ticks n b κ U) (source b κ A a C ε)
      (saved (wd n (wide n b) κ) (8*κ) (target A a C ε) A D) := by
  intro D
  have l := h.mono (more n b)
  have ht := targetBits h ha hc he
  exact (initT h ha hc he κ).seqT ((testT h ha hc he κ).seqT
    ((chooseT ho l ht ε).seqT (emitT l (selectedRoom q κ U l ht ε) κ (8*κ) _)))
theorem billT (n b κ U : ℕ) : ticks n b κ U = ticks n b κ 0 + calls n * U := by
  unfold ticks
  dsimp only [choiceTime,Box.join]
  rw [bill n (wide n b) κ U]
  omega
open Growth
theorem polynomial : Poly (fun p => ticks p.1 p.2.1 p.2.2 0 + calls p.1) := by
  have w := g_Trial_wd first wideG third
  have setup := g_Trial_Box_join (setupG Symmetric.planG) (g_Compact_charge first (constant 8) w)
  have chooseG := add (g_Trial_time first wideG third (constant 0)) (g_Trial_onesCost first w)
  exact add (g_Trial_Box_join setup (g_Trial_Box_join (testG first w)
    (g_Trial_Box_join chooseG (emitG first w)))) (g_Trial_calls first)
theorem timed :
    ∃ d : ℕ, ∀ {α : Type} {n b κ U : ℕ} [NeZero n] {A : MatrixQ n} {a C ε : ℚ}
      {o : Weak.Port α} {q : OracleQ n}, port o q (wide n b) κ U →
      ∀ (h : WL.Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)),
      let D := selected q κ U (h.mono (more n b)) (targetBits h ha hc he) ε
      (run o).Runs (boundTime n b κ d U) (source b κ A a C ε)
        (saved (wd n (wide n b) κ) (8*κ) (target A a C ε) A D) := by
  obtain ⟨d,t⟩ := polynomial
  refine ⟨d,?_⟩
  intro α n b κ U _ A a C ε o q ho h ha hc he
  exact (runT ho h ha hc he).mono ((billT n b κ U).le.trans (absorb (t (n,b,κ)) U))
end GraphRegularity.Gate.Trial.Symmetric
