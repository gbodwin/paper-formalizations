import OnlineReachabilityPreservers.ZoneLindenCut

/-! Choose the number of colors from the increase in a projection mean.
A six-times bound within the selection suffices once its mean has
increased by a factor 16/13. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem scale {I : Type*} (d : I → ℕ) {c m N : ℕ}
    (pn : 0 < N) (pc : 0 < c) (dense : 8*N ≤ M)
    (rise : 16*(M*c) ≤ 13*(m*N)) (upper : ∀ i, d i*c ≤ 6*m) :
    ∃ r : ℕ, 0 < r ∧ 16*(r*(M*c)) ≤ 13*(m*N) ∧ ∀ i, d i ≤ 4*(r*(4*M/N)) := by
  have pm : 0 < M := by omega
  have pos : 0 < 16*(M*c) := by positivity
  let r := 13*(m*N)/(16*(M*c))
  have pr : 0 < r := Nat.div_pos rise pos
  have paid : r*(16*(M*c)) ≤ 13*(m*N) := Nat.div_mul_le_self _ _
  have left : 13*(m*N) < (r+1)*(16*(M*c)) := by
    rw [Nat.mul_comm (r+1)]
    exact Nat.lt_mul_div_succ _ pos
  refine ⟨r,pr,by linarith only [paid],fun i => ?_⟩
  have a : 13*(m*N) ≤ 2*r*(16*(M*c)) :=
    left.le.trans (Nat.mul_le_mul_right _ (by omega))
  have b := Nat.mul_le_mul_left (13*N) (upper i)
  have w := Nat.mul_le_mul_left (r*c) (River.floor_bound pn dense)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pc pn)
  nlinarith only [a,b,w,show 0 ≤ r*c*M by omega]

end OnlineReachabilityPreservers.Linden
