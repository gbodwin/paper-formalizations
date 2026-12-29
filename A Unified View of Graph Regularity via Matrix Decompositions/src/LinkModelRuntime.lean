import LinkModelScale
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

namespace Estimate
open Price
structure CostCase where
  n : ℕ
  r : ℕ
  w : ℕ
  D : ℕ
  e : ℕ
  dim : D ≤ 2^e*(n+1)
  cap : Join.cap n D r ≤ 2^e*(2*(n+1)^2)
def size (a : CostCase) := a.n+a.r+a.w+2^a.e
theorem nG : Poly size CostCase.n :=
  small _ (by intro p;unfold size;generalize (2:ℕ)^p.e = t;omega)
theorem rG : Poly size CostCase.r :=
  small _ (by intro p;unfold size;generalize (2:ℕ)^p.e = t;omega)
theorem wG : Poly size CostCase.w :=
  small _ (by intro p;unfold size;generalize (2:ℕ)^p.e = t;omega)
theorem eG : Poly size (fun p => 2^p.e) := small _ (by intro p;unfold size;omega)
theorem totalG : Poly size (fun p => time p.n p.r p.w p.D) := by
  apply runtimeG nG rG wG
  · obtain ⟨d,t⟩ := mul eG (add nG (constant 1))
    exact ⟨d,fun p => p.dim.trans (t p)⟩
  · obtain ⟨d,t⟩ := mul eG (mul (constant 2) (square (add nG (constant 1))))
    exact ⟨d,fun p => p.cap.trans (t p)⟩
end Estimate
def money (n r w e d : ℕ) := (2*(n+r+w+2))^d + 2^((e+1)*d)
theorem chargeBound :
    ∃ d : ℕ, ∀ {n r w s L q : ℕ} {p : Params}, r ≤ s → (p.K:ℝ) ≤ L → 1/(p.eps:ℝ) ≤ q →
      time n r w (Dynamic.grid r n p.K p.eps) ≤ money n r w (exponent s L q) d := by
  obtain ⟨d,h⟩ := Estimate.totalG
  refine ⟨d,?_⟩
  intro n r w s L q p hr hk hq
  obtain ⟨a,b⟩ := scaleBound hr (gridBound p hr hk hq n)
  let e := exponent s L q
  have t := separate n r w e d 0
  rw [limit,bound,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at t
  exact (h ⟨n,r,w,_,e,a,b⟩).trans t
end Model
end GraphRegularity.Gate.Trial.Handoff
