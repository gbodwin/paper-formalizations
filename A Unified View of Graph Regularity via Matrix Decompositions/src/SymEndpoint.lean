import SymDecode
import SymAccuracy
import SymProgram
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
open Algorithmic Algorithmic.Arithmetic Calibration
theorem priceBound {u : ℕ} (h : U ≤ (n+b+κ+2)^u) (d : ℕ) :
    boundTime n b κ d U ≤ (n+b+κ+2)^(d+u+1) := by
  let x := n+b+κ+2
  have p : 1 ≤ x^u := Nat.one_le_pow _ _ (by unfold x;omega)
  have l : U+1 ≤ x^(u+1) := by
    rw [pow_succ]
    apply le_trans (show U+1 ≤ x^u*2 by change U ≤ x^u at h;omega)
    exact Nat.mul_le_mul_left _ (by unfold x;omega)
  rw [Nat.add_assoc d u 1,pow_add]
  exact Nat.mul_le_mul_left _ l
/-- The supplied compact data include a positive precision request ε, the two
prefix constants a and C, and a common magnitude bit bound b. Both ordered
halves and the full numeric symmetric model and residual are written. -/
theorem ten (u : ℕ) :
    ∃ d : ℕ, ∀ {α : Type} {n b κ U s : ℕ} [NeZero n] {A : MatrixQ n} {a C ε : ℚ}
      {G : Graph (Fin n)} {o : Weak.Port α} {q : OracleQ n},
      port o q (wide n b) κ U → U ≤ (n+b+κ+2)^u → 0 < κ → CutGuarantee q κ →
      (∀ M : Mat (Fin n), Quad.VectorEstimate M) →
      WL.Sized b A → Bits b (a:ℝ) → Bits b (C:ℝ) → Bits b (ε:ℝ) →
      pack A = G.adj → 0 < (ε:ℝ) → 1 ≤ (a:ℝ) → 1 ≤ (C:ℝ) →
      1 / (ε:ℝ)^2 ≤ (a:ℝ)*s → (∃ v, Pseudo G.adj v s ((C:ℝ)*W G)) →
      ∃ D : Machine.Record n,
        let w := wd n (wide n b) κ
        let p := saved w (8*κ) (target A a C ε) A D
        (run o).Runs ((n+b+κ+2)^d) (source b κ A a C ε) p ∧
        describes w p A D ∧ Valid (Machine.output D) ∧
        pack (result D.t) = Positive.sym (Machine.output D).F ∧
        pack (leftover A D) = G.adj - full (Machine.output D).e (pack (result D.t)) ∧
        SignedGuarantee G (Machine.output D) κ a C ε := by
  obtain ⟨d,t⟩ := timed
  refine ⟨d+u+1,?_⟩
  intro α n b κ U s _ A a C ε G o q ho hu hk hq vec h ba bc be hg he ha hc hs pr
  let l := h.mono (more n b)
  let ht := targetBits h ba bc be
  let D := selected q κ U l ht ε
  have z := selectedRoom q κ U l ht ε
  refine ⟨D,(t ho h ba bc be).mono (priceBound hu d),
    describesSaved (safeAll l z κ) _ _,recordValid _,pairedValue _,?_,
    accurate hg l ht he ha hc hs pr hk hq vec U⟩
  rw [leftoverValue,hg,pairedValue]
end GraphRegularity.Gate.Trial.Symmetric
