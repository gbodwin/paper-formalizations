import KeyStrong
import KeySixteen
namespace GraphRegularity.Gate.Blocks.Strong
theorem tariff (n k b U : ℕ) : duration n k b U = duration n k b 0 + k*k*U := by
  unfold duration Stream.duration Stream.per Ask.time serve loan
  dsimp only
  ring
theorem allowance {n : ℕ} (P : Occ.Part (Fin n)) (b U : ℕ) :
    duration n P.k b U ≤ duration n P.k b 0 + n*n*U := by
  have h : P.k ≤ n := by simpa using P.size
  rw [tariff]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)) _
end GraphRegularity.Gate.Blocks.Strong
namespace GraphRegularity.Gate.Key
open Machine
theorem prepareBudget {n b : ℕ} {w : DistQ n} (hw : WL.Sized b w)
    (hn : ∀ i, 0 ≤ w i) (D : ℕ) : Input (b+D) D w :=
  ⟨hw.mono (Nat.le_add_right _ _),hn,Nat.le_add_left _ _⟩
theorem gridCapacity (n r : ℕ) (K ε : ℝ) :
    let a := 2 + ⌈4*(r:ℝ)*K/ε⌉₊
    Join.cap n (Dynamic.grid r n K ε) r ≤ (n+1)*((a*(2*r))^(2*r)*(2*(n+1))) := by
  have t := Dynamic.gridBound (K := K) (δ := ε/2) n r
  rw [show 2 * (ε/2) = ε by ring] at t
  exact Nat.mul_le_mul_left _ t
end GraphRegularity.Gate.Key
