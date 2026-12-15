import OnlineReachabilityPreservers.ZoneLindenDense

/-! A square bound on masses of subsets controls the whole loss from a
single projection. It does not require any uniform maximum. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

variable {I V : Type*} [Fintype I] {X : I → Finset V} {c N m : ℕ}

def Weak (X : I → Finset V) (c m : ℕ) :=
  ∀ S : Finset I, c*(∑ i ∈ S, (X i).card)^2 ≤ S.card*m^2

theorem spillBound (w : Weak X c m) (D : ℕ) :
    4*D*c*spill X D ≤ m^2 := by
  have u : c*(bulk X D)^2 ≤ (heavy X D).card*m^2 := w _
  rw [← heavyBill X D] at u
  by_cases pos : 0 < (heavy X D).card
  · apply Nat.le_of_mul_le_mul_left _ pos
    have bound := Nat.mul_le_mul_left c (show 4*spill X D*(D*(heavy X D).card) ≤ (spill X D+D*(heavy X D).card)^2 by nlinarith [sq_nonneg ((spill X D : ℤ) - (D:ℤ)*(heavy X D).card)])
    nlinarith only [u,bound]
  have zero : heavy X D = ∅ := card_eq_zero.mp (by omega)
  have h := heavyBill X D
  simp [bulk,zero] at h
  simp [h]

theorem scaledSpill (w : Weak X c m) (pn : 0 < N) (dense : 8*N ≤ M) (r : ℕ) :
    31*(r*(M*c))*(N*spill X (r*(4*M/N))) ≤ 2*(N*m)^2 := by
  have floor := River.floor_bound pn dense
  have cap := spillBound w (r*(4*M/N))
  nlinarith only [Nat.mul_le_mul_left (r*c*N*spill X (r*(4*M/N))) floor,
    Nat.mul_le_mul_left (N*N) cap]

end OnlineReachabilityPreservers.Linden
