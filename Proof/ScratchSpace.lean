import Sweeps
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}
variable {d : Rows n m} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}

theorem clip_space (n m b q : ℕ) :
    let s := Meter.input n m b q
    8*s < 2^(2*s+1) ∧ digits q ≤ s ∧ b+b ≤ 2*s+1 := by
  intro s
  have hs : 2 ≤ s := by unfold s Meter.input digits;omega
  refine ⟨?_,by unfold s Meter.input;omega,by unfold s Meter.input;omega⟩
  rw [show 2*s+1 = s+1+s by omega,pow_add]
  have h : 8 ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 3 ≤ s+1 by omega)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (by decide : 1 < 2)) (by decide))
    (Nat.mul_le_mul_right _ h)

theorem workspace (D : Meter.Dim) :
    let z := scale D
    256*z^2 < 2^(16*z^2) ∧ width D.n D.b ≤ 16*z^2 ∧
      2*(D.b+(Meter.lifted D * Meter.lifted D+1))+1 ≤ 16*z^2 := by
  intro z
  obtain ⟨hz,hn,_,_,_,hb⟩ := room D
  change 16 ≤ z at hz
  have hz' : 16 ≤ z^2 := power hz (by omega) 2 (by decide)
  refine ⟨?_,?_,by nlinarith⟩
  · have hh := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 8+z^2 ≤ 16*z^2 by omega)
    apply lt_of_lt_of_le _ hh
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (by decide)) (by decide)
  · have h : D.b+1 ≤ z := by omega
    apply le_trans (width_polynomial _ _)
    unfold space
    have h₁ : 4*D.n*D.n ≤ 4*z*z := by gcongr <;> omega
    have h₂ : D.n*(D.b+1) ≤ z*z := by gcongr;omega
    nlinarith

theorem prices_fit (hd : Represents d G w A b) (ha : A.Nonempty) (h : q < m)
    (k : Key (n*(m+2*q+1))) :
    Fits (16*(scale ⟨n,m,b,q,h⟩)^2) ((Ports.product d q).price d A k) := by
  apply (Ports.price_bits _ ha hd k).widen
  have hh := (workspace ⟨n,m,b,q,h⟩).2.2
  unfold Meter.lifted at hh
  dsimp only at hh
  omega

end LightEFTSpanners.NativeWeighted.Layers.Tariff
