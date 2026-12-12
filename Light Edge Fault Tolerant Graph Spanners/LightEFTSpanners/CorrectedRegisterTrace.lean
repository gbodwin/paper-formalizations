import LightEFTSpanners.CorrectedSeedExecutionBounds

/-! Bound the operands at every matrix on the solver path of every
purchase round. The path continues only on a failed rescaling step.
The register bound includes the terminal matrix, even at zero fuel. -/
namespace LightEFTSpanners.StrictLP.Meter
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty J]

def InRegisters (d r C : ℕ) : ℕ → (J → I → ℤ) → Prop :=
  Nat.rec (fun a => Operands a (2^baseBits d r C)) (fun _ next a =>
    Operands a (2^baseBits d r C) ∧ ∀ b, solveStep a (gridSize I) = some b →
      next (fun j => alter (gridSize I) b (a j)))

theorem in_registers {a : J → I → ℤ} {d r C R : ℕ}
    (hd : Fintype.card I ≤ d) (hr : Fintype.card J ≤ r) (hs : Safe C R a) :
    InRegisters d r C R a := by
  induction R generalizing a with
  | zero => exact operands hs hd hr
  | succ R ih =>
    change Sized a C ∧ ∀ b, solveStep a (gridSize I) = some b →
      Safe C R (fun j => alter (gridSize I) b (a j)) at hs
    exact ⟨operands hs.1 hd hr,fun b hb => ih (hs.2 b hb)⟩

end LightEFTSpanners.StrictLP.Meter

namespace LightEFTSpanners.SeedMatrix.Meter
open Raw Raw.Binary SeedBudget StrictLP
variable {n q : ℕ} {xs : List (Row n)}

def PurchaseRegisters (xs : List (Row n)) (q : ℕ) : Prop :=
  ∀ B ≤ top xs, ∀ r < xs.length, ∀ e : Key n,
    let F := (buy xs q ((xs.length+1)*B) r).1
    let T := (xs.length+1)*B+r
    let R := limit (Fintype.card (Col n)) (exponent (Col n) (boundA xs q T) (denom xs))
    (ask xs q F e T).1 = query xs q F e T ∧
    (ask xs q F e T).2 ≤ probeSlots n xs.length (rowBits xs) ∧
    StrictLP.Meter.InRegisters (dim n) (count n) (heightBits n xs.length (rowBits xs)) R
      (system none (denom xs) (forms xs q F e T))

theorem purchase_registers (hv : Valid xs) (hq : q+1 ≤ n) : PurchaseRegisters xs q := by
  intro B hB r hr e F T R
  obtain ⟨he,hc⟩ := loaded hv hq hB hr e
  refine ⟨he,hc,StrictLP.Meter.in_registers (dim_bound n) ?_ (actually_safe hv hq hB hr e)⟩
  rw [Fintype.card_fin]
  exact count_bound

end LightEFTSpanners.SeedMatrix.Meter
