import LinkTransport
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Transport
open Growth
variable {x y : Unary.Params → ℕ}
theorem power (a : Poly x) (u : ℕ) : Poly (fun p => x p ^ u) := by
  obtain ⟨d,v⟩ := a
  exact ⟨d*u,fun p => by rw [pow_mul];exact Nat.pow_le_pow_left (v p) _⟩
def fee (u n w : ℕ) := (load n w+2)^u
theorem widthG : Poly (fun p => scale p.1 p.2.1 p.2.2) :=
  g_Trial_wd first (g_Trial_toleranceBits first second third) third
theorem massG : Poly (fun p => load p.1 (scale p.1 p.2.1 p.2.2)) :=
  mul (mul first first) (add widthG (constant 1))
theorem serviceG (u : ℕ) :
    Poly (fun p => price p.1 (scale p.1 p.2.1 p.2.2) (fee u p.1 (scale p.1 p.2.1 p.2.2))) := by
  simp only [cost]
  have t := add first (constant 1)
  exact add (add (add (power (add massG (constant 2)) u) (mul (constant 4) massG))
    (mul (constant 2) (add t t))) (constant 9)
theorem polynomial (u d : ℕ) :
    ∃ f : ℕ, ∀ n k κ e U : ℕ, U ≤ fee u n (scale n k κ) →
    bound n k κ e d (price n (scale n k κ) U) ≤ (n+k+κ+2)^f + 2^((e+1)*d) := by
  have h : Poly (fun p => 2*(p.1+p.2.1+p.2.2+2)) :=
    mul (constant 2) (add (add (add first second) third) (constant 2))
  obtain ⟨f,v⟩ := add (power h d) (mul (g_Trial_fastCalls first) (serviceG u))
  refine ⟨f,?_⟩
  intro n k κ e U hu
  rw [bound,add_right_comm]
  apply Nat.add_le_add_right
  refine le_trans ?_ (v (n,k,κ))
  dsimp only
  rw [cost,cost]
  gcongr
theorem callCounts (n κ : ℕ) :
    calls n = n^2*(n*(n+1)^2+1)*(n^2+2) ∧
    fastCalls n = n*(n*(n+1)^2+1)*(n^2+2) ∧
    Cost.innerBudget n (8*κ) = n*(32*n*κ+1)^2+1 := by
  refine ⟨rfl,rfl,?_⟩
  unfold Cost.innerBudget;ring
end Transport
end GraphRegularity.Gate.Trial.Handoff
